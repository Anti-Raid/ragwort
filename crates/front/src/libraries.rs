//! Pre-built library modules shared across arenas and loaded on demand.
//!
//! A [`Library`] declares a static module (name, source files, dependencies, and intrinsics).
//! [`Libraries::build`] compiles and initializes a set of libraries once into heap images; each arena
//! then lazily loads only the libraries it actually requires.
//!
//! Language-specific compilation is provided by a [`Load`] implementation (e.g. in `ragwort-modules-core`).
//!
//! ```text
//! static QUEUE: Library = Library { name: "std/queue", implicit: &[&SCHEME], files: &[LibraryFile::scheme("queue.rg", QUEUE_SOURCE)], intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
//!
//! // Once at startup:
//! let libraries = Libraries::build(&SchemeLoader, &[&QUEUE], 64 << 20, ragwort_vm::Runs::boxed)?;
//! // Per arena:
//! let shelf = arena.mutate(|mc| libraries.start(mc))?;
//! let mut resolver = libraries.resolver(shelf, None);
//! ```
//!
//! Libraries listed in [`Library::implicit`] are imported automatically without explicit `require`.
//!
//! # Sharing and linking
//!
//! Frozen data (such as bytecode) is shared across arenas; mutable heap objects and hash seeds are
//! instantiated per arena (see [`image::Template`]). Images reference their dependencies by link
//! rather than duplicating them, so loading a library loads its transitive dependencies first.
//!
//! # Constraints
//!
//! Each library executes once during [`Libraries::build`] and its resulting state is snapshotted:
//! - Top-level initialization must be deterministic and independent of external state (e.g. wall-clock time).
//! - Top-level variables cannot retain host-owned values (images cannot serialize them), though procedures may create them at runtime.
//! - Top-level initialization must not mutate objects owned by other libraries; such mutations are not captured in any image.
//!
//! # Visibility
//!
//! Only libraries included in the [`Libraries`] set can be loaded, and [`Libraries::resolver`] can
//! further restrict which library names an arena may require.

use ragwort_types::gc::image::{Exports, Known, SaveError};
use ragwort_types::gc::{Arena, Gc, Mutation, OutOfMemory, Value};
use ragwort_types::symbol::Symbols;
use ragwort_types::vector::{ImmutableVector, Vector, Vectors};
use ragwort_vm_core::objects::{Condition, ConditionFields, Module};
use ragwort_vm_core::{IntrinsicTable, Fault, Groups, MakeRunner, Outcome, PrinterDef, SEGMENT};

use crate::image::{self, ImageError, Template};
use crate::module::{Loaded, Resolver};
use crate::Callable;

/// Static descriptor for a shared library module (see [module docs](self)). `F` is the source-file descriptor consumed by [`Load`].
///
/// - `name`: Module name used in `require` (e.g. `std/queue`).
/// - `implicit`: Libraries imported implicitly in order (later exports shadow earlier ones); built as transitive dependencies.
/// - `files`: Source files in compilation order, sharing one top-level body.
/// - `intrinsics`: Extra intrinsic groups accessible via `rg/intr` (must be present in the build VM).
/// - `printer`: Value printer for interpolated strings.
/// - `requires`: Libraries explicitly required by this library; built as transitive dependencies.
#[derive(Debug)]
pub struct Library<F: 'static> {
    pub name: &'static str,
    pub implicit: &'static [&'static Library<F>],
    pub files: &'static [F],
    pub intrinsics: &'static [&'static IntrinsicTable],
    pub printer: Option<&'static PrinterDef>,
    pub requires: &'static [&'static Library<F>],
}

impl<F: 'static> Clone for Library<F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F: 'static> Copy for Library<F> {}

/// Language-specific loader that compiles a [`Library`]'s source files into a module.
pub trait Load {
    /// Source-file descriptor type.
    type File: PartialEq + 'static;
    /// Compilation error type.
    type Error;
    /// Build identifier stamped into library images (see [`image::stamp`]).
    const BUILD: &'static str;

    /// Compiles `library`, interning names in `symbols`, using VM/visible intrinsics `callable`,
    /// pre-initialized `implicit` modules, and `resolver` for explicit requires.
    fn load<'gc>(
        &self,
        mc: &Mutation<'gc>,
        symbols: Symbols<'gc>,
        library: &'static Library<Self::File>,
        callable: Callable,
        implicit: &[Gc<'gc, Module>],
        resolver: &mut dyn Resolver<'gc>,
    ) -> Result<Loaded<'gc>, Self::Error>;
}

/// Failure from [`Libraries::build`]; `E` is the [`Load::Error`] type.
#[derive(Debug)]
pub enum BuildError<E> {
    OutOfMemory,
    /// Two distinct libraries share this name.
    SameName(&'static str),
    /// Circular dependency involving this library.
    Cycle(&'static str),
    /// Compilation failed for `library`.
    Load { library: &'static str, error: E },
    /// Top-level initialization of `library` raised an exception (with `fault` if it was a VM fault).
    Raised { library: &'static str, fault: Option<Fault> },
    /// Failed to serialize `library` into a heap image (see [`SaveError`]).
    Save { library: &'static str, error: SaveError },
    Image(ImageError),
}

impl<E> From<OutOfMemory> for BuildError<E> {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

/// A serialized library image and the object indices exported to downstream images.
struct Linked {
    template: Template,
    exports: Vec<u32>,
}

/// A built library entry; `needs` lists transitive dependency indices in ascending order.
struct Built {
    name: &'static str,
    image: Linked,
    needs: Vec<usize>,
}

/// Pre-built set of shared libraries (see [module docs](self)).
pub struct Libraries {
    libraries: Vec<Built>,
    warnings: Vec<(&'static str, String)>,
}

/// Cross-image object references as `(image_index, object_index)` pairs.
type Imports = Vec<(u32, u32)>;

/// Build-arena GC roots.
const SYMBOLS: usize = 0;
/// Cons-list of saved-object vectors per image, newest first.
const SAVED: usize = 1;
/// Cons-list of built modules, newest first.
const MODULES: usize = 2;
/// Vector of initialization thunks for the currently executing library.
const THUNKS: usize = 3;
const ROOTS: usize = 4;

impl Libraries {
    /// Builds `libraries` and their transitive dependencies in a temporary arena of `limit` bytes
    /// using the standard intrinsic groups and `runner`.
    pub fn build<L: Load>(loader: &L, libraries: &[&'static Library<L::File>], limit: usize, runner: MakeRunner) -> Result<Self, BuildError<L::Error>> {
        Self::build_with(loader, libraries, limit, ragwort_intrinsics::STANDARD, runner)
    }

    /// Like [`Libraries::build`], targeting VMs with intrinsic `groups` (images only load into VMs
    /// whose leading groups match `groups`; see [`crate::image::stamp_for`]).
    pub fn build_with<L: Load>(loader: &L, libraries: &[&'static Library<L::File>], limit: usize, groups: Groups, runner: MakeRunner) -> Result<Self, BuildError<L::Error>> {
        let order = ordered(libraries)?;
        let printers: Vec<&'static PrinterDef> = order.iter().filter_map(|library| library.printer).collect();
        let mut arena = Arena::new(limit, ROOTS);
        arena.mutate(|mc| {
            mc.set_root(SYMBOLS, Symbols::of_arena(mc)?.value(mc));
            Ok::<(), BuildError<L::Error>>(())
        })?;
        let mut saved = Vec::with_capacity(order.len());
        // Cross-image object references per built image.
        let mut imports: Vec<Imports> = Vec::with_capacity(order.len());
        let mut warnings = Vec::new();
        for (position, library) in order.iter().enumerate() {
            let callable = Callable::new(groups, library.intrinsics);
            let thunks = arena.mutate(|mc| compile(mc, loader, library, callable, &order[..position], &mut warnings))?;
            run(&mut arena, thunks, library.name, groups, runner)?;
            let (bytes, imported) = save(&mut arena, L::BUILD, groups, library.name)?;
            saved.push(bytes);
            imports.push(imported);
        }
        let mut built: Vec<Built> = Vec::with_capacity(order.len());
        for (position, library) in order.iter().enumerate() {
            let mut exports: Vec<u32> = imports.iter().flatten().filter(|&&(image, _)| image as usize == position).map(|&(_, place)| place).collect();
            exports.sort_unstable();
            exports.dedup();
            let image = Linked { template: Template::new(L::BUILD, groups, &saved[position], printers.iter().copied()).map_err(BuildError::Image)?, exports };
            // Collect direct and transitive dependencies (earlier libraries already have complete `needs`).
            let mut needs: Vec<usize> = imports[position].iter().map(|&(image, _)| image as usize).collect();
            for required in library.requires.iter().chain(library.implicit.iter()) {
                needs.extend(order.iter().position(|other| other.name == required.name));
            }
            let mut index = 0;
            while index < needs.len() {
                let further = built[needs[index]].needs.clone();
                needs.extend(further);
                index += 1;
            }
            needs.sort_unstable();
            needs.dedup();
            built.push(Built { name: library.name, image, needs });
        }
        Ok(Self { libraries: built, warnings })
    }

    /// Returns formatted compilation warnings `(library_name, message)` (via [`Warning::describe`](crate::module::Warning::describe)).
    pub fn warnings(&self) -> &[(&'static str, String)] {
        &self.warnings
    }

    /// Returns the built library names in topological build order.
    pub fn names(&self) -> impl Iterator<Item = &'static str> + '_ {
        self.libraries.iter().map(|library| library.name)
    }

    /// Allocates an empty [`Shelf`] for a new arena. Callers must root the shelf to keep it alive.
    pub fn start<'gc>(&self, mc: &Mutation<'gc>) -> Result<Shelf<'gc>, OutOfMemory> {
        let symbols = Symbols::of_arena(mc)?;
        let slots = Vectors::new(mc).make(Shelf::IMAGES + 2 * self.libraries.len(), Value::FALSE)?;
        slots.items(mc).set(mc, Shelf::SYMBOLS, symbols.value(mc));
        Ok(Shelf(slots))
    }

    /// Returns the module for `name`, lazily loading it and its dependencies into the arena if needed,
    /// or `None` if not in this set. Safe to call during compilation because libraries are already initialized.
    pub fn require<'gc>(&self, mc: &Mutation<'gc>, shelf: Shelf<'gc>, name: &str) -> Result<Option<Gc<'gc, Module>>, ImageError> {
        let Some(position) = self.libraries.iter().position(|library| library.name == name) else { return Ok(None) };
        for &needed in &self.libraries[position].needs {
            self.load(mc, shelf, needed)?;
        }
        self.load(mc, shelf, position).map(Some)
    }

    /// Loads library `position` into `shelf` if not already loaded. Assumes all `needs` are loaded.
    fn load<'gc>(&self, mc: &Mutation<'gc>, shelf: Shelf<'gc>, position: usize) -> Result<Gc<'gc, Module>, ImageError> {
        let malformed = ImageError::Load(ragwort_types::gc::image::LoadError::Malformed);
        let items = shelf.0.items(mc);
        if let Some(module) = items.get(Shelf::IMAGES + 2 * position + 1).downcast::<Module>(mc) {
            return Ok(module);
        }
        let mut links = Vec::with_capacity(position);
        for (earlier, library) in self.libraries.iter().enumerate().take(position) {
            links.push(ImmutableVector::of(items.get(Shelf::IMAGES + 2 * earlier)).map(|objects| Exports { places: &library.image.exports, objects }));
        }
        let image = &self.libraries[position].image;
        let loaded = image.template.load_linked(mc, &links, &image.exports)?;
        let &[module] = loaded.roots.as_slice() else { return Err(malformed) };
        let Some(module) = module.downcast::<Module>(mc) else { return Err(malformed) };
        items.set(mc, Shelf::IMAGES + 2 * position, Vectors::new(mc).immutable_from_slice(&loaded.exported).map_err(out_of_memory)?.value(mc));
        items.set(mc, Shelf::IMAGES + 2 * position + 1, Value::object(mc, module));
        Ok(module)
    }

    /// Returns a [`Resolver`] backed by `shelf` that lazily loads libraries on require.
    /// `allowed` restricts visible library names (`None` permits all libraries in the set).
    pub fn resolver<'a, 'gc>(&'a self, shelf: Shelf<'gc>, allowed: Option<&'a [&'a str]>) -> Requires<'a, 'gc> {
        Requires { libraries: self, shelf, allowed, failed: None }
    }
}

fn out_of_memory(_: OutOfMemory) -> ImageError {
    ImageError::Load(ragwort_types::gc::image::LoadError::OutOfMemory)
}

/// Per-arena state for a [`Libraries`] set: a vector holding the symbol table in slot 0 followed by
/// two slots per library `(exported_objects, module)`, both `#f` until loaded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shelf<'gc>(Vector<'gc>);

impl<'gc> Shelf<'gc> {
    const SYMBOLS: usize = 0;
    const IMAGES: usize = 1;

    /// Downcasts `value` to a [`Shelf`] if it has the expected vector layout.
    pub fn of(mc: &Mutation<'gc>, value: Value<'gc>) -> Option<Self> {
        let slots = Vector::of(value)?;
        let items = slots.items(mc);
        if items.len() >= Self::IMAGES && Symbols::of(items.get(Self::SYMBOLS)).is_some() {
            Some(Self(slots))
        } else {
            None
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.0.value(mc)
    }

    pub fn symbols(self, mc: &Mutation<'gc>) -> Symbols<'gc> {
        Symbols::of(self.0.items(mc).get(Self::SYMBOLS)).expect("a shelf holds the symbol table")
    }

    /// Returns the number of libraries loaded in this arena.
    pub fn loaded(self, mc: &Mutation<'gc>) -> usize {
        let items = self.0.items(mc);
        (Self::IMAGES..items.len()).step_by(2).filter(|&slot| items.get(slot + 1).downcast::<Module>(mc).is_some()).count()
    }
}

/// [`Resolver`] that lazily loads libraries from a [`Libraries`] set (see [`Libraries::resolver`]).
pub struct Requires<'a, 'gc> {
    libraries: &'a Libraries,
    shelf: Shelf<'gc>,
    allowed: Option<&'a [&'a str]>,
    failed: Option<ImageError>,
}

impl Requires<'_, '_> {
    /// Returns the last [`ImageError`] if loading a required library failed (which caused resolution to return `None`).
    pub fn failed(&self) -> Option<&ImageError> {
        self.failed.as_ref()
    }
}

impl<'gc> Resolver<'gc> for Requires<'_, 'gc> {
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        if self.allowed.is_some_and(|allowed| !allowed.contains(&name)) {
            return None;
        }
        match self.libraries.require(mc, self.shelf, name) {
            Ok(module) => module,
            Err(error) => {
                self.failed = Some(error);
                None
            }
        }
    }
}

/// Topologically sorts `libraries` and their transitive dependencies (dependencies first).
fn ordered<F: PartialEq + 'static, E>(libraries: &[&'static Library<F>]) -> Result<Vec<&'static Library<F>>, BuildError<E>> {
    struct Visit<F: 'static> {
        library: &'static Library<F>,
        next: usize,
    }
    let mut order: Vec<&'static Library<F>> = Vec::new();
    for &library in libraries {
        let mut path = vec![Visit { library, next: 0 }];
        while let Some(visit) = path.last_mut() {
            let library = visit.library;
            if let Some(placed) = order.iter().find(|placed| placed.name == library.name) {
                if placed.files != library.files {
                    return Err(BuildError::SameName(library.name));
                }
                path.pop();
                continue;
            }
            let wanted = library.implicit.iter().chain(library.requires.iter()).nth(visit.next).copied();
            match wanted {
                Some(required) => {
                    visit.next += 1;
                    if path.iter().any(|earlier| earlier.library.name == required.name) {
                        return Err(BuildError::Cycle(required.name));
                    }
                    path.push(Visit { library: required, next: 0 });
                }
                None => {
                    order.push(library);
                    path.pop();
                }
            }
        }
    }
    Ok(order)
}

/// Compiles `library` in the build arena, prepending its module to `MODULES`, storing its thunks in
/// `THUNKS`, and appending any warnings. Returns the thunk count.
fn compile<'gc, L: Load>(
    mc: &Mutation<'gc>,
    loader: &L,
    library: &'static Library<L::File>,
    callable: Callable,
    built: &[&'static Library<L::File>],
    warnings: &mut Vec<(&'static str, String)>,
) -> Result<usize, BuildError<L::Error>> {
    let symbols = Symbols::of(mc.root(SYMBOLS)).expect("the symbol table");
    let mut resolver = Earlier { built, required: library.requires };
    let mut implicit = Vec::with_capacity(library.implicit.len());
    for used in library.implicit {
        implicit.push(module_of(mc, built, used.name).expect("a library is built after the libraries that it uses"));
    }
    let loaded = loader.load(mc, symbols, library, callable, &implicit, &mut resolver).map_err(|error| BuildError::Load { library: library.name, error })?;
    for warning in &loaded.warnings {
        warnings.push((library.name, warning.describe(mc)));
    }
    let pairs = ragwort_types::pair::Pairs::new(mc);
    mc.set_root(MODULES, pairs.cons(Value::object(mc, loaded.module), mc.root(MODULES))?.value(mc));
    mc.set_root(THUNKS, Vectors::new(mc).from_slice(&loaded.thunks)?.value(mc));
    Ok(loaded.thunks.len())
}

/// Looks up the already-built module for `name` in the newest-first `MODULES` root.
fn module_of<'gc, F: 'static>(mc: &Mutation<'gc>, built: &[&'static Library<F>], name: &str) -> Option<Gc<'gc, Module>> {
    let position = built.iter().position(|library| library.name == name)?;
    let pairs = ragwort_types::pair::Pairs::new(mc);
    pairs.elements(mc.root(MODULES)).nth(built.len() - 1 - position)?.downcast::<Module>(mc)
}

/// Build-time resolver restricted to libraries listed in `required` that have already been built.
struct Earlier<'a, F: 'static> {
    built: &'a [&'static Library<F>],
    required: &'static [&'static Library<F>],
}

impl<'gc, F: 'static> Resolver<'gc> for Earlier<'_, F> {
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        if !self.required.iter().any(|library| library.name == name) {
            return None;
        }
        module_of(mc, self.built, name)
    }
}

/// Runs all thunks in `THUNKS` sequentially using a single runner (reusing its stack across thunks
/// so GC pressure does not accumulate), then clears `THUNKS` and collects.
fn run<E>(arena: &mut Arena, thunks: usize, library: &'static str, groups: Groups, make: MakeRunner) -> Result<(), BuildError<E>> {
    let mut runner = make(groups, SEGMENT, u64::MAX);
    for index in 0..thunks {
        let started = arena.mutate(|mc| {
            let thunk = Vector::of(mc.root(THUNKS)).expect("the thunks").items(mc).get(index);
            runner.start(mc, thunk, &[])
        });
        if let Err(fault) = started {
            return Err(BuildError::Raised { library, fault: Some(fault) });
        }
        loop {
            let step = arena.step(|mc| match runner.run(mc) {
                Ok(Outcome::Paused) => Ok(false),
                Ok(Outcome::Done(_)) => Ok(true),
                Ok(Outcome::Raised(raised)) => Err(raised.downcast::<Condition>(mc).and_then(|condition| condition.failure(mc)).map(|failure| failure.fault)),
                Ok(_) => Err(Some(Fault::Malformed)),
                Err(fault) => Err(Some(fault)),
            });
            match step {
                Ok(Ok(true)) => break,
                Ok(Ok(false)) => {}
                Ok(Err(fault)) => return Err(BuildError::Raised { library, fault }),
                Err(_) => return Err(BuildError::OutOfMemory),
            }
        }
    }
    drop(runner);
    arena.mutate(|mc| mc.set_root(THUNKS, Value::NULL));
    arena.collect();
    Ok(())
}

/// Saves the most recently built module as a linked image against all previously saved images,
/// returning `(image_bytes, imports)`.
fn save<E>(arena: &mut Arena, build: &str, groups: Groups, name: &'static str) -> Result<(Vec<u8>, Imports), BuildError<E>> {
    arena.mutate(|mc| {
        let (pairs, vectors) = (ragwort_types::pair::Pairs::new(mc), Vectors::new(mc));
        // `SAVED` is newest-first; image indices are oldest-first (0-based).
        let earlier: Vec<Value> = pairs.elements(mc.root(SAVED)).collect();
        let mut known = Known::default();
        for (back, objects) in earlier.iter().enumerate() {
            let objects = Vector::of(*objects).expect("the objects of an image").items(mc);
            known.add((earlier.len() - 1 - back) as u32, (0..objects.len()).map(|at| objects.get(at)));
        }
        let module = pairs.elements(mc.root(MODULES)).next().expect("the module that was built");
        let saved = image::save_linked(mc, build, groups, &[module], &known).map_err(|error| BuildError::Save { library: name, error })?;
        let objects = vectors.from_slice(&saved.objects)?;
        mc.set_root(SAVED, pairs.cons(objects.value(mc), mc.root(SAVED))?.value(mc));
        Ok((saved.bytes, saved.imports))
    })
}
