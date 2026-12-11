//! Modules built ahead of time and shared between arenas.
//!
//! A [`PrebuiltModule`] declares a module statically: its name, source files, the prebuilt modules it requires, and its intrinsics.
//! [`Bundle::build`] compiles and runs a set of them once, and saves each as an image. Each arena then loads only the modules its code
//! requires, when it first requires them.
//!
//! A [`Load`] implementation compiles the source, such as the one in `ragwort-modules-core`.
//!
//! ```text
//! static QUEUE: PrebuiltModule = PrebuiltModule { name: "std/queue", implicit: &[&SCHEME], files: &[ModuleFile::scheme("queue.rg", QUEUE_SOURCE)], intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
//!
//! // Once at startup:
//! let bundle = Bundle::build(&SchemeLoader, &[&QUEUE], 64 << 20, ragwort_vm::MachineRunner::boxed)?;
//! // Per arena:
//! let shelf = arena.mutate(|mc| bundle.start(mc))?;
//! let mut resolver = bundle.resolver(shelf, None);
//! ```
//!
//! The modules of [`PrebuiltModule::implicit`] are imported without a `require`.
//!
//! # Sharing and linking
//!
//! Frozen data, such as bytecode, is shared between arenas. Mutable objects and hash seeds are made in each arena (see
//! [`image::Template`]). An image refers to the objects of the images it depends on by link, so loading a module loads its dependencies
//! first.
//!
//! # Constraints
//!
//! Each module's top level runs once, in [`Bundle::build`], and its state is saved:
//! - The top level must be deterministic and must not depend on outside state, such as the time.
//! - Top-level variables cannot keep host values, which images cannot save. Procedures may still make them at run time.
//! - The top level must not change objects of other modules. Such changes are in no image.
//!
//! # Visibility
//!
//! An arena can load only the modules of its [`Bundle`], and [`Bundle::resolver`] can restrict which of them it may require.

use ragwort_types::gc::image::{Exports, Known, SaveError};
use ragwort_types::gc::{Arena, Gc, Mutation, OutOfMemory, Value};
use ragwort_types::symbol::Symbols;
use ragwort_types::vector::{ImmutableVector, Vector, Vectors};
use ragwort_vm_core::objects::{Condition, ConditionFields, Module};
use ragwort_vm_core::{IntrinsicTable, Fault, Groups, MakeRunner, Outcome, PrinterDef, SEGMENT};

use crate::image::{self, ImageError, Template};
use crate::module::{Loaded, Resolver};
use crate::Callable;

/// A module to build ahead of time (see [module docs](self)). `F` describes a source file for the [`Load`].
///
/// - `name`: Module name used in `require` (e.g. `std/queue`).
/// - `implicit`: Prebuilt modules imported without a `require`, in order (later exports shadow earlier ones); built as dependencies.
/// - `files`: Source files in compilation order, sharing one top-level body.
/// - `intrinsics`: Extra intrinsic groups accessible via `rg/intr` (must be present in the build VM).
/// - `printer`: Value printer for interpolated strings.
/// - `requires`: Prebuilt modules that this module's code requires; built as dependencies.
#[derive(Debug)]
pub struct PrebuiltModule<F: 'static> {
    pub name: &'static str,
    pub implicit: &'static [&'static PrebuiltModule<F>],
    pub files: &'static [F],
    pub intrinsics: &'static [&'static IntrinsicTable],
    pub printer: Option<&'static PrinterDef>,
    pub requires: &'static [&'static PrebuiltModule<F>],
}

impl<F: 'static> Clone for PrebuiltModule<F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F: 'static> Copy for PrebuiltModule<F> {}

/// Language-specific loader that compiles a [`PrebuiltModule`]'s source files into a module.
pub trait Load {
    /// Source-file descriptor type.
    type File: PartialEq + 'static;
    /// Compilation error type.
    type Error;
    /// Build identifier stamped into the images (see [`image::stamp`]).
    const BUILD: &'static str;

    /// Compiles `prebuilt`, interning names in `symbols`, using VM/visible intrinsics `callable`,
    /// pre-initialized `implicit` modules, and `resolver` for explicit requires.
    fn load<'gc>(
        &self,
        mc: &Mutation<'gc>,
        symbols: Symbols<'gc>,
        prebuilt: &'static PrebuiltModule<Self::File>,
        callable: Callable,
        implicit: &[Gc<'gc, Module>],
        resolver: &mut dyn Resolver<'gc>,
    ) -> Result<Loaded<'gc>, Self::Error>;
}

/// Failure from [`Bundle::build`]; `E` is the [`Load::Error`] type.
#[derive(Debug)]
pub enum BundleError<E> {
    OutOfMemory,
    /// Two different prebuilt modules share this name.
    SameName(&'static str),
    /// Circular dependency involving this module.
    Cycle(&'static str),
    /// Compilation failed for `module`.
    Load { module: &'static str, error: E },
    /// Top-level initialization of `module` raised an exception (with `fault` if it was a VM fault).
    Raised { module: &'static str, fault: Option<Fault> },
    /// Failed to serialize `module` into a heap image (see [`SaveError`]).
    Save { module: &'static str, error: SaveError },
    Image(ImageError),
}

impl<E> From<OutOfMemory> for BundleError<E> {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

/// A serialized module image and the object indices exported to downstream images.
struct Linked {
    template: Template,
    exports: Vec<u32>,
}

/// A built module; `needs` lists transitive dependency indices in ascending order.
struct Built {
    name: &'static str,
    image: Linked,
    needs: Vec<usize>,
}

/// Prebuilt modules, linked to each other and shared between arenas (see [module docs](self)).
pub struct Bundle {
    modules: Vec<Built>,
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
/// Vector of initialization thunks for the module being built.
const THUNKS: usize = 3;
const ROOTS: usize = 4;

impl Bundle {
    /// Builds `modules` and their transitive dependencies in a temporary arena of `limit` bytes
    /// using the standard intrinsic groups and `runner`.
    pub fn build<L: Load>(loader: &L, modules: &[&'static PrebuiltModule<L::File>], limit: usize, runner: MakeRunner) -> Result<Self, BundleError<L::Error>> {
        Self::build_with(loader, modules, limit, ragwort_intrinsics::STANDARD, runner)
    }

    /// Like [`Bundle::build`], targeting VMs with intrinsic `groups` (images only load into VMs
    /// whose leading groups match `groups`; see [`crate::image::stamp_for`]).
    pub fn build_with<L: Load>(loader: &L, modules: &[&'static PrebuiltModule<L::File>], limit: usize, groups: Groups, runner: MakeRunner) -> Result<Self, BundleError<L::Error>> {
        let order = ordered(modules)?;
        let printers: Vec<&'static PrinterDef> = order.iter().filter_map(|prebuilt| prebuilt.printer).collect();
        let mut arena = Arena::new(limit, ROOTS);
        arena.mutate(|mc| {
            mc.set_root(SYMBOLS, Symbols::of_arena(mc)?.value(mc));
            Ok::<(), BundleError<L::Error>>(())
        })?;
        let mut saved = Vec::with_capacity(order.len());
        // Cross-image object references per built image.
        let mut imports: Vec<Imports> = Vec::with_capacity(order.len());
        let mut warnings = Vec::new();
        for (position, prebuilt) in order.iter().enumerate() {
            let callable = Callable::new(groups, prebuilt.intrinsics);
            let thunks = arena.mutate(|mc| compile(mc, loader, prebuilt, callable, &order[..position], &mut warnings))?;
            run(&mut arena, thunks, prebuilt.name, groups, runner)?;
            let (bytes, imported) = save(&mut arena, L::BUILD, groups, prebuilt.name)?;
            saved.push(bytes);
            imports.push(imported);
        }
        let mut built: Vec<Built> = Vec::with_capacity(order.len());
        for (position, prebuilt) in order.iter().enumerate() {
            let mut exports: Vec<u32> = imports.iter().flatten().filter(|&&(image, _)| image as usize == position).map(|&(_, place)| place).collect();
            exports.sort_unstable();
            exports.dedup();
            let image = Linked { template: Template::new(L::BUILD, groups, &saved[position], printers.iter().copied()).map_err(BundleError::Image)?, exports };
            // Collect direct and transitive dependencies (earlier modules already have complete `needs`).
            let mut needs: Vec<usize> = imports[position].iter().map(|&(image, _)| image as usize).collect();
            for required in prebuilt.requires.iter().chain(prebuilt.implicit.iter()) {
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
            built.push(Built { name: prebuilt.name, image, needs });
        }
        Ok(Self { modules: built, warnings })
    }

    /// Returns formatted compilation warnings `(module_name, message)` (via [`Warning::describe`](crate::module::Warning::describe)).
    pub fn warnings(&self) -> &[(&'static str, String)] {
        &self.warnings
    }

    /// Returns the names of the built modules in topological build order.
    pub fn names(&self) -> impl Iterator<Item = &'static str> + '_ {
        self.modules.iter().map(|prebuilt| prebuilt.name)
    }

    /// Allocates an empty [`Shelf`] for a new arena. Callers must root the shelf to keep it alive.
    pub fn start<'gc>(&self, mc: &Mutation<'gc>) -> Result<Shelf<'gc>, OutOfMemory> {
        let symbols = Symbols::of_arena(mc)?;
        let slots = Vectors::new(mc).make(Shelf::IMAGES + 2 * self.modules.len(), Value::FALSE)?;
        slots.items(mc).set(mc, Shelf::SYMBOLS, symbols.value(mc));
        Ok(Shelf(slots))
    }

    /// Returns the module for `name`, lazily loading it and its dependencies into the arena if needed,
    /// or `None` if not in this bundle. Safe to call during compilation because prebuilt modules are already initialized.
    pub fn require<'gc>(&self, mc: &Mutation<'gc>, shelf: Shelf<'gc>, name: &str) -> Result<Option<Gc<'gc, Module>>, ImageError> {
        let Some(position) = self.modules.iter().position(|prebuilt| prebuilt.name == name) else { return Ok(None) };
        for &needed in &self.modules[position].needs {
            self.load(mc, shelf, needed)?;
        }
        self.load(mc, shelf, position).map(Some)
    }

    /// Loads module `position` into `shelf` if not already loaded. Assumes all `needs` are loaded.
    fn load<'gc>(&self, mc: &Mutation<'gc>, shelf: Shelf<'gc>, position: usize) -> Result<Gc<'gc, Module>, ImageError> {
        let malformed = ImageError::Load(ragwort_types::gc::image::LoadError::Malformed);
        let items = shelf.0.items(mc);
        if let Some(module) = items.get(Shelf::IMAGES + 2 * position + 1).downcast::<Module>(mc) {
            return Ok(module);
        }
        let mut links = Vec::with_capacity(position);
        for (earlier, prebuilt) in self.modules.iter().enumerate().take(position) {
            links.push(ImmutableVector::of(items.get(Shelf::IMAGES + 2 * earlier)).map(|objects| Exports { places: &prebuilt.image.exports, objects }));
        }
        let image = &self.modules[position].image;
        let loaded = image.template.load_linked(mc, &links, &image.exports)?;
        let &[module] = loaded.roots.as_slice() else { return Err(malformed) };
        let Some(module) = module.downcast::<Module>(mc) else { return Err(malformed) };
        items.set(mc, Shelf::IMAGES + 2 * position, Vectors::new(mc).immutable_from_slice(&loaded.exported).map_err(out_of_memory)?.value(mc));
        items.set(mc, Shelf::IMAGES + 2 * position + 1, Value::object(mc, module));
        Ok(module)
    }

    /// Returns a [`Resolver`] backed by `shelf` that lazily loads prebuilt modules on require.
    /// `allowed` restricts the names it may load (`None` permits every module of the bundle).
    pub fn resolver<'a, 'gc>(&'a self, shelf: Shelf<'gc>, allowed: Option<&'a [&'a str]>) -> Requires<'a, 'gc> {
        Requires { bundle: self, shelf, allowed, failed: None }
    }
}

fn out_of_memory(_: OutOfMemory) -> ImageError {
    ImageError::Load(ragwort_types::gc::image::LoadError::OutOfMemory)
}

/// Per-arena state for a [`Bundle`]: a vector holding the symbol table in slot 0 followed by
/// two slots per prebuilt module `(exported_objects, module)`, both `#f` until loaded.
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

    /// Returns the number of prebuilt modules loaded in this arena.
    pub fn loaded(self, mc: &Mutation<'gc>) -> usize {
        let items = self.0.items(mc);
        (Self::IMAGES..items.len()).step_by(2).filter(|&slot| items.get(slot + 1).downcast::<Module>(mc).is_some()).count()
    }
}

/// [`Resolver`] that lazily loads prebuilt modules from a [`Bundle`] (see [`Bundle::resolver`]).
pub struct Requires<'a, 'gc> {
    bundle: &'a Bundle,
    shelf: Shelf<'gc>,
    allowed: Option<&'a [&'a str]>,
    failed: Option<ImageError>,
}

impl Requires<'_, '_> {
    /// Returns the last [`ImageError`] if loading a required module failed (which caused resolution to return `None`).
    pub fn failed(&self) -> Option<&ImageError> {
        self.failed.as_ref()
    }
}

impl<'gc> Resolver<'gc> for Requires<'_, 'gc> {
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        if self.allowed.is_some_and(|allowed| !allowed.contains(&name)) {
            return None;
        }
        match self.bundle.require(mc, self.shelf, name) {
            Ok(module) => module,
            Err(error) => {
                self.failed = Some(error);
                None
            }
        }
    }
}

/// Topologically sorts `modules` and their transitive dependencies (dependencies first).
fn ordered<F: PartialEq + 'static, E>(modules: &[&'static PrebuiltModule<F>]) -> Result<Vec<&'static PrebuiltModule<F>>, BundleError<E>> {
    struct Visit<F: 'static> {
        prebuilt: &'static PrebuiltModule<F>,
        next: usize,
    }
    let mut order: Vec<&'static PrebuiltModule<F>> = Vec::new();
    for &prebuilt in modules {
        let mut path = vec![Visit { prebuilt, next: 0 }];
        while let Some(visit) = path.last_mut() {
            let prebuilt = visit.prebuilt;
            if let Some(placed) = order.iter().find(|placed| placed.name == prebuilt.name) {
                if placed.files != prebuilt.files {
                    return Err(BundleError::SameName(prebuilt.name));
                }
                path.pop();
                continue;
            }
            let wanted = prebuilt.implicit.iter().chain(prebuilt.requires.iter()).nth(visit.next).copied();
            match wanted {
                Some(required) => {
                    visit.next += 1;
                    if path.iter().any(|earlier| earlier.prebuilt.name == required.name) {
                        return Err(BundleError::Cycle(required.name));
                    }
                    path.push(Visit { prebuilt: required, next: 0 });
                }
                None => {
                    order.push(prebuilt);
                    path.pop();
                }
            }
        }
    }
    Ok(order)
}

/// Compiles `prebuilt` in the build arena, prepending its module to `MODULES`, storing its thunks in
/// `THUNKS`, and appending any warnings. Returns the thunk count.
fn compile<'gc, L: Load>(
    mc: &Mutation<'gc>,
    loader: &L,
    prebuilt: &'static PrebuiltModule<L::File>,
    callable: Callable,
    built: &[&'static PrebuiltModule<L::File>],
    warnings: &mut Vec<(&'static str, String)>,
) -> Result<usize, BundleError<L::Error>> {
    let symbols = Symbols::of(mc.root(SYMBOLS)).expect("the symbol table");
    let mut resolver = Earlier { built, required: prebuilt.requires };
    let mut implicit = Vec::with_capacity(prebuilt.implicit.len());
    for used in prebuilt.implicit {
        implicit.push(module_of(mc, built, used.name).expect("a module is built after the modules that it uses"));
    }
    let loaded = loader.load(mc, symbols, prebuilt, callable, &implicit, &mut resolver).map_err(|error| BundleError::Load { module: prebuilt.name, error })?;
    for warning in &loaded.warnings {
        warnings.push((prebuilt.name, warning.describe(mc)));
    }
    let pairs = ragwort_types::pair::Pairs::new(mc);
    mc.set_root(MODULES, pairs.cons(Value::object(mc, loaded.module), mc.root(MODULES))?.value(mc));
    mc.set_root(THUNKS, Vectors::new(mc).from_slice(&loaded.thunks)?.value(mc));
    Ok(loaded.thunks.len())
}

/// Looks up the already-built module for `name` in the newest-first `MODULES` root.
fn module_of<'gc, F: 'static>(mc: &Mutation<'gc>, built: &[&'static PrebuiltModule<F>], name: &str) -> Option<Gc<'gc, Module>> {
    let position = built.iter().position(|prebuilt| prebuilt.name == name)?;
    let pairs = ragwort_types::pair::Pairs::new(mc);
    pairs.elements(mc.root(MODULES)).nth(built.len() - 1 - position)?.downcast::<Module>(mc)
}

/// Build-time resolver restricted to the modules listed in `required` that have already been built.
struct Earlier<'a, F: 'static> {
    built: &'a [&'static PrebuiltModule<F>],
    required: &'static [&'static PrebuiltModule<F>],
}

impl<'gc, F: 'static> Resolver<'gc> for Earlier<'_, F> {
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        if !self.required.iter().any(|prebuilt| prebuilt.name == name) {
            return None;
        }
        module_of(mc, self.built, name)
    }
}

/// Runs all thunks in `THUNKS` sequentially using a single runner (reusing its stack across thunks
/// so GC pressure does not accumulate), then clears `THUNKS` and collects.
fn run<E>(arena: &mut Arena, thunks: usize, module: &'static str, groups: Groups, make: MakeRunner) -> Result<(), BundleError<E>> {
    let mut runner = make(groups, SEGMENT, u64::MAX);
    for index in 0..thunks {
        let started = arena.mutate(|mc| {
            let thunk = Vector::of(mc.root(THUNKS)).expect("the thunks").items(mc).get(index);
            runner.start(mc, thunk, &[])
        });
        if let Err(fault) = started {
            return Err(BundleError::Raised { module, fault: Some(fault) });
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
                Ok(Err(fault)) => return Err(BundleError::Raised { module, fault }),
                Err(_) => return Err(BundleError::OutOfMemory),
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
fn save<E>(arena: &mut Arena, build: &str, groups: Groups, name: &'static str) -> Result<(Vec<u8>, Imports), BundleError<E>> {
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
        let saved = image::save_linked(mc, build, groups, &[module], &known).map_err(|error| BundleError::Save { module: name, error })?;
        let objects = vectors.from_slice(&saved.objects)?;
        mc.set_root(SAVED, pairs.cons(objects.value(mc), mc.root(SAVED))?.value(mc));
        Ok((saved.bytes, saved.imports))
    })
}
