//! The code generator: L5 to a module of compiled code. See `ABI.md`, section 4.18.
//!
//! Each L5 function becomes one Wasm function for each of its regions (`flow`), and one resume function for each
//! region head, which a pause record names. The first region of a function is its entry: the funcref table holds it at
//! the function's index from the module's table base, so a closure of the function names it. The resume functions follow
//! the entries in the table.
//!
//! This round compiles data operations and control flow inside a function. Calls, guards, requests, machine operations and
//! host calls fail with [`CompileError::NotYet`].

use std::collections::{HashMap, HashSet};

use ragwort_common_compiler::l5::{self, End, Inst};
use ragwort_common_compiler::{CompileError, CompilerOptions, Pipeline, Prim, ir, module};
use ragwort_common_front::{BackendCompile, Lowered, Made};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::bytevector::{AnyBytevector, Bytevectors};
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::layout::{OBJECT_TAG, TAG_MASK};
use ragwort_common_types::pair::Pair;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::{Keyword, Symbol};
use ragwort_common_types::vector::{AnyVector, Vectors};
use ragwort_common_core::{Fault, Request};
use ragwort_common_core::objects::{self, ModuleFields};
use ragwort_wasm_layout::objects::{WasmClauses, WasmClausesFields};
use ragwort_wasm_layout::{PARAMS_MAX, RECORD_HEADER_SLOTS, WINDOW_FRAME, WINDOW_VALUES};
use wasm_encoder::{BlockType, ConstExpr, EntityType, Function, GlobalSection, GlobalType, ImportSection, MemArg, MemArgTarget, TypeSection, ValType};

use crate::{Convention, RUNTIME_MODULE, Scratch};

mod builder;
mod flow;
mod function;

use flow::{Flow, Resume};
pub use builder::{Builder, Linked, LinkedForm};

#[cfg(test)]
#[path = "tests/codegen.rs"]
mod tests;

/// The most parameters of a region function. A region whose head has more live values fails with
/// [`CompileError::TooLarge`].
const MAX_REGION_PARAMS: usize = 1000;

/// The most locals of one Wasm function, past which a compile fails with [`CompileError::TooLarge`].
const MAX_LOCALS: usize = 50_000;

/// The units of compile work that each constant object costs, besides its items and its text.
const CONSTANT_WORK: u64 = 64;

/// The units of compile work that each item of a pair or vector constant costs.
const ITEM_WORK: u64 = 16;

/// The first item of a program value, which marks it as one. See [`Compiled::to_value`].
const PROGRAM_MARK: i64 = 0x7761_736d;

/// The items of a program value. See [`Compiled::to_value`].
const PROGRAM_ITEMS: usize = 7;

/// A runtime export that compiled code calls, besides the fast paths' and the convention's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Extra {
    MakeCaseClosure,
    ClosureSet,
    ClosureGet,
    RootWindow,
    IntrinsicApply,
    ApplySpread,
    SetWinders,
    Running,
    MakeCoroutine,
    ErrorIrritants,
}

impl Extra {
    const ALL: [Extra; 10] = [
        Extra::MakeCaseClosure,
        Extra::ClosureSet,
        Extra::ClosureGet,
        Extra::RootWindow,
        Extra::IntrinsicApply,
        Extra::ApplySpread,
        Extra::SetWinders,
        Extra::Running,
        Extra::MakeCoroutine,
        Extra::ErrorIrritants,
    ];

    fn name(self) -> &'static str {
        match self {
            Extra::MakeCaseClosure => "gc_make_case_closure",
            Extra::ClosureSet => "gc_closure_set",
            Extra::ClosureGet => "gc_closure_get",
            Extra::RootWindow => "gc_root_window",
            Extra::IntrinsicApply => "gc_intrinsic_apply",
            Extra::ApplySpread => "gc_apply_spread",
            Extra::SetWinders => "gc_set_winders",
            Extra::Running => "gc_running",
            Extra::MakeCoroutine => "gc_make_coroutine",
            Extra::ErrorIrritants => "gc_error_irritants",
        }
    }

    fn params(self) -> &'static [ValType] {
        match self {
            Extra::MakeCaseClosure => &[ValType::I32, ValType::I64, ValType::I32],
            Extra::ClosureSet => &[ValType::I64, ValType::I32, ValType::I64],
            Extra::ClosureGet | Extra::MakeCoroutine => &[ValType::I64, ValType::I32],
            Extra::RootWindow | Extra::Running => &[],
            Extra::IntrinsicApply => &[ValType::I32, ValType::I32],
            Extra::ApplySpread => &[ValType::I64, ValType::I64],
            Extra::SetWinders | Extra::ErrorIrritants => &[ValType::I64],
        }
    }

    fn results(self) -> &'static [ValType] {
        match self {
            Extra::MakeCaseClosure
            | Extra::ClosureGet
            | Extra::IntrinsicApply
            | Extra::Running
            | Extra::MakeCoroutine
            | Extra::ErrorIrritants => &[ValType::I64],
            Extra::ClosureSet | Extra::RootWindow | Extra::ApplySpread | Extra::SetWinders => &[ValType::I32],
        }
    }

    /// The function index of the import.
    fn index(self) -> u32 {
        Convention::IMPORTED_FUNCTIONS + self as u32
    }
}

/// A module of compiled code and what a host needs to load it. See `ABI.md`, section 4.18.
#[derive(Clone, Debug, PartialEq)]
pub struct Compiled {
    /// The module's bytes.
    pub bytes: Vec<u8>,
    /// The constants that the program vector holds from item `PROGRAM_CONSTANTS`, in order.
    pub constants: Vec<Constant>,
    /// The funcref-table slots that the module fills from its table base.
    pub table_size: u32,
    /// The table slot, from the table base, of the program's body: a procedure of no arguments.
    pub root: u32,
    /// The count of module variables that the code reads or writes: one more than the highest slot number.
    pub slots: u32,
    /// The inline table-read cells that the module's `init` asks the runtime for. See `ABI.md`, section 4.12.
    pub cells: u32,
}

/// A constant that the loader makes in the runtime. Parts that are other constants come earlier in the list.
#[derive(Clone, Debug, PartialEq)]
pub enum Constant {
    String(String),
    /// An interned symbol of this name.
    Symbol(String),
    /// An interned keyword (`#:name`).
    Keyword(String),
    /// A flonum that does not fit in a value word.
    Flonum(f64),
    Pair(Part, Part),
    /// An immutable vector.
    Vector(Vec<Part>),
    /// A `case-lambda` clause table: `(rel_func_offset, encoded_arity)` entries in declaration order.
    Clauses(Vec<(u32, u32)>),
    /// The variables of the library of this name, which the host registered with the runtime. Code reads them through the
    /// library's own vector, so it sees later stores. See `ABI.md`, section 4.18.
    Module(String),
}

/// The data of a library module that ran on the VM, for a runtime that runs code importing it. See
/// [`library_image`].
#[derive(Clone, Debug, PartialEq)]
pub struct LibraryImage {
    /// The library's name, as a [`Constant::Module`] names it.
    pub name: String,
    /// The objects that the items refer to, each after its parts.
    pub constants: Vec<Constant>,
    /// One item for each of the library's variables.
    pub items: Vec<Part>,
}

/// Copies the variables of `module`, a library that ran on the VM, as data. A variable whose value no constant can hold, such
/// as a procedure, is `UNDEFINED` in the image, so code that reads it raises `unbound`. Charges compile work for each item.
pub fn library_image<'gc>(mc: &Mutation<'gc>, module: Value<'gc>) -> Result<LibraryImage, CompileError> {
    let library = module.downcast::<objects::Module>(mc).ok_or(CompileError::NotYet("a library that is no module"))?;
    let name = module_name(mc, library)?;
    let items = library.items(mc);
    let mut constants = Constants::new();
    let mut parts = Vec::with_capacity(items.len());
    for index in 0..items.len() {
        mc.spend_work(ITEM_WORK)?;
        let value = items.get(index);
        if !is_object(value.to_bits()) {
            parts.push(Part::Bits(value.to_bits()));
            continue;
        }
        // A constant that fails part-way leaves its finished parts in the list, which costs room but changes nothing.
        match constants.index(mc, value) {
            Ok(position) => parts.push(Part::Constant(position)),
            Err(CompileError::NotYet(_)) => parts.push(Part::Bits(Value::UNDEFINED.to_bits())),
            Err(error) => return Err(error),
        }
    }
    Ok(LibraryImage { name, constants: constants.list, items: parts })
}

/// Returns the name of `module`, a string or a symbol.
fn module_name<'gc>(mc: &Mutation<'gc>, module: ragwort_common_types::gc::Gc<'gc, objects::Module>) -> Result<String, CompileError> {
    let strings = Strings::new(mc);
    let name = module.name(mc);
    if let Some(text) = strings.string(name) {
        return Ok(string::to_string(&strings, text));
    }
    if let Some(symbol) = Symbol::of(name) {
        return Ok(string::to_string(&strings, symbol.name(mc)));
    }
    Err(CompileError::NotYet("a module constant without a name"))
}

/// An item of a pair or vector constant.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Part {
    /// A value word that needs no object.
    Bits(u64),
    /// An earlier constant, by its position in [`Compiled::constants`].
    Constant(u32),
}

/// Returns whether `bits` refers to an object.
pub(crate) fn is_object(bits: u64) -> bool {
    bits & TAG_MASK == OBJECT_TAG
}

/// The constants of a compile, each made once. Each one costs compile work for itself, its items and its text, so a large
/// constant counts against the compile's allowance.
struct Constants<'gc> {
    list: Vec<Constant>,
    /// The value of each constant, in the order of `list`.
    values: Vec<Value<'gc>>,
    index_of: HashMap<u64, u32>,
}

impl<'gc> Constants<'gc> {
    fn new() -> Constants<'gc> {
        Constants { list: Vec::new(), values: Vec::new(), index_of: HashMap::new() }
    }

    /// Returns the position of the object `root` in the list, adding it and its parts first.
    fn index(&mut self, mc: &Mutation<'gc>, root: Value<'gc>) -> Result<u32, CompileError> {
        if let Some(found) = self.index_of.get(&root.to_bits()) {
            return Ok(*found);
        }
        // Parts go first, with an explicit stack. An entry is opened when its parts are pushed, and added once they are
        // all in the list. A part that is open is its own ancestor: a cycle.
        let mut stack = vec![(root, false)];
        let mut open: HashSet<u64> = HashSet::new();
        while let Some(&(value, opened)) = stack.last() {
            let bits = value.to_bits();
            if self.index_of.contains_key(&bits) {
                stack.pop();
                continue;
            }
            if opened {
                let constant = self.constant(mc, value)?;
                let position = u32::try_from(self.list.len()).map_err(|_| CompileError::TooManyConstants)?;
                self.list.push(constant);
                self.values.push(value);
                self.index_of.insert(bits, position);
                open.remove(&bits);
                stack.pop();
                continue;
            }
            open.insert(bits);
            if let Some(top) = stack.last_mut() {
                top.1 = true;
            }
            mc.spend_work(CONSTANT_WORK)?;
            for part in parts_of(mc, value)? {
                let part_bits = part.to_bits();
                if !is_object(part_bits) || self.index_of.contains_key(&part_bits) {
                    continue;
                }
                if open.contains(&part_bits) {
                    return Err(CompileError::NotYet("a cyclic constant"));
                }
                stack.push((part, false));
            }
        }
        self.index_of.get(&root.to_bits()).copied().ok_or(CompileError::NotYet("a constant of this kind"))
    }

    /// Adds a `case-lambda` clause table constant and returns its position in [`Compiled::constants`].
    fn add_clauses(&mut self, mc: &Mutation<'gc>, entries: &[(u32, u32)]) -> Result<u32, CompileError> {
        mc.spend_work(CONSTANT_WORK + (entries.len() as u64).saturating_mul(ITEM_WORK))?;
        let clauses = WasmClauses::new(mc, entries.len(), 0).map_err(|_| CompileError::OutOfMemory)?;
        let items = clauses.items(mc);
        for (i, &(rel, arity)) in entries.iter().enumerate() {
            items.set(mc, i, u64::from(rel) | (u64::from(arity) << 32));
        }
        let value = Value::object(mc, clauses);
        let position = u32::try_from(self.list.len()).map_err(|_| CompileError::TooManyConstants)?;
        self.list.push(Constant::Clauses(entries.to_vec()));
        self.values.push(value);
        self.index_of.insert(value.to_bits(), position);
        Ok(position)
    }

    fn part(&self, value: Value<'_>) -> Part {
        let bits = value.to_bits();
        if is_object(bits) {
            Part::Constant(self.index_of.get(&bits).copied().unwrap_or(0))
        } else {
            Part::Bits(bits)
        }
    }

    /// Returns the constant for `value`, whose parts are in the list already.
    fn constant(&self, mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Constant, CompileError> {
        if value.is_flonum() {
            let double = value.as_flonum(mc).ok_or(CompileError::NotYet("a constant of this kind"))?;
            return Ok(Constant::Flonum(double));
        }
        if let Some(pair) = Pair::of(value) {
            return Ok(Constant::Pair(self.part(pair.head(mc)), self.part(pair.tail(mc))));
        }
        if let Some(vector) = AnyVector::of(value) {
            mc.spend_work((vector.len(mc) as u64).saturating_mul(ITEM_WORK))?;
            let mut items = Vec::with_capacity(vector.len(mc));
            for index in 0..vector.len(mc) {
                let item = vector.get(mc, index).ok_or(CompileError::NotYet("a constant of this kind"))?;
                items.push(self.part(item));
            }
            return Ok(Constant::Vector(items));
        }
        let strings = Strings::new(mc);
        if let Some(string) = strings.string(value) {
            let text = string::to_string(&strings, string);
            mc.spend_work(text.len() as u64)?;
            return Ok(Constant::String(text));
        }
        if let Some(symbol) = Symbol::of(value) {
            if !symbol.is_interned(mc) {
                return Err(CompileError::NotYet("an uninterned symbol constant"));
            }
            let name = string::to_string(&strings, symbol.name(mc));
            mc.spend_work(name.len() as u64)?;
            return Ok(Constant::Symbol(name));
        }
        if let Some(keyword) = Keyword::of(value) {
            let name = string::to_string(&strings, keyword.symbol(mc).name(mc));
            mc.spend_work(name.len() as u64)?;
            return Ok(Constant::Keyword(name));
        }
        if let Some(clauses) = value.downcast::<WasmClauses>(mc) {
            let items = clauses.items(mc);
            mc.spend_work((items.len() as u64).saturating_mul(ITEM_WORK))?;
            let mut entries = Vec::with_capacity(items.len());
            for i in 0..items.len() {
                let packed = items.get(i);
                entries.push((packed as u32, (packed >> 32) as u32));
            }
            return Ok(Constant::Clauses(entries));
        }
        if let Some(module) = value.downcast::<objects::Module>(mc) {
            let name = module_name(mc, module)?;
            mc.spend_work(name.len() as u64)?;
            return Ok(Constant::Module(name));
        }
        Err(CompileError::NotYet("a constant of this kind"))
    }
}

/// Returns item `index` of the program value `vector`, or `#f` past its end.
fn program_item<'gc>(mc: &Mutation<'gc>, vector: AnyVector<'gc>, index: usize) -> Value<'gc> {
    vector.get(mc, index).unwrap_or(Value::FALSE)
}

/// Returns the values that the constant `value` holds, charging compile work for each.
fn parts_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Vec<Value<'gc>>, CompileError> {
    let mut parts = Vec::new();
    if let Some(pair) = Pair::of(value) {
        mc.spend_work(2 * ITEM_WORK)?;
        parts.push(pair.head(mc));
        parts.push(pair.tail(mc));
    } else if let Some(vector) = AnyVector::of(value) {
        mc.spend_work((vector.len(mc) as u64).saturating_mul(ITEM_WORK))?;
        for index in 0..vector.len(mc) {
            if let Some(item) = vector.get(mc, index) {
                parts.push(item);
            }
        }
    }
    Ok(parts)
}

/// Where each function of the module goes.
struct Plan {
    /// For each L5 function, the Wasm function index of each head's region function, by block.
    regions: Vec<HashMap<u32, u32>>,
    /// For each L5 function, the table slot, from the table base, of each head's resume function, by block.
    resumes: Vec<HashMap<u32, u32>>,
    /// For each L5 function, the Wasm function index of each head's resume function, by block.
    resume_functions: Vec<HashMap<u32, u32>>,
    /// For each L5 function and each guard index, the table slot of its self-catch shim (used on direct raises/faults).
    guard_self: Vec<Vec<Option<u32>>>,
    /// Table slot of the form's shared `receive` continuation shim, if the form uses `Request::Receive`.
    receive_resume: Option<u32>,
    /// Table slot of the form's shared tail-`collect` continuation shim, if the form uses tail `Request::Collect`.
    collect_tail_resume: Option<u32>,
    /// For each L5 function, the closure arity word: `required | (optional << ARITY_OPTIONAL_SHIFT) | (rest ? ARITY_REST : 0)`.
    arities: Vec<u32>,
    /// For each L5 function that is a `case-lambda` (multi-clause or `takes_none`), the index of its `WasmClauses` constant.
    clauses: Vec<Option<u32>>,
    /// The type index of a region function by its parameter count.
    region_types: HashMap<usize, u32>,
    /// The global that holds `gc_root_window()`.
    roots: u32,
    /// The global that holds the byte offset of the program's root slot.
    program: u32,
    /// The global that holds the address of the module's inline table-read cells.
    cells: u32,
    /// The table slots that the forms before this one took, from the table base.
    table: u32,
}

/// Compiles `program` to a module. Fails with [`CompileError::NotYet`] if it uses what this round cannot compile.
pub fn compile<'gc>(mc: &Mutation<'gc>, program: &l5::Program<'_, 'gc>) -> Result<Compiled, CompileError> {
    compile_with_values(mc, program).map(|(compiled, _values)| compiled)
}

/// Compiles `program` as [`compile`] does, and also returns the value of each constant, in the order of
/// [`Compiled::constants`].
fn compile_with_values<'gc>(mc: &Mutation<'gc>, program: &l5::Program<'_, 'gc>) -> Result<(Compiled, Vec<Value<'gc>>), CompileError> {
    let mut builder = Builder::new();
    let (form, values) = builder.add(mc, program, "init")?;
    let linked = builder.finish();
    let compiled = Compiled {
        bytes: linked.bytes,
        constants: form.constants,
        table_size: linked.table_size,
        root: form.root,
        slots: form.slots,
        cells: form.cells,
    };
    Ok((compiled, values))
}

/// The type of a module's `init`. The region types follow it.
const INIT_TYPE: u32 = Convention::DECLARED_TYPES + Extra::ALL.len() as u32;

/// The index of a module's first own function, its `init`. Imported functions come before it.
const FIRST_OWN: u32 = Convention::IMPORTED_FUNCTIONS + Extra::ALL.len() as u32;

/// The globals that each module of a form declares after the convention's: `roots`, `program` and `cells` of [`Plan`].
const OWN_GLOBALS: u32 = 3;

/// The sections that every module of compiled code starts with: the convention's types, imports and globals, the
/// imports of [`Extra`], and the type of `init`.
struct Prefix {
    types: TypeSection,
    imports: ImportSection,
    globals: GlobalSection,
    convention: Convention,
}

impl Prefix {
    fn declare() -> Prefix {
        let mut types = TypeSection::new();
        let mut imports = ImportSection::new();
        let mut globals = GlobalSection::new();
        let convention = Convention::declare(&mut types, &mut imports, &mut globals);
        for (position, extra) in (0..).zip(Extra::ALL) {
            types.ty().function(extra.params().iter().copied(), extra.results().iter().copied());
            imports.import(RUNTIME_MODULE, extra.name(), EntityType::Function(Convention::DECLARED_TYPES + position));
        }
        types.ty().function([ValType::I32], [ValType::I32]);
        Prefix { types, imports, globals, convention }
    }

    /// Declares the [`OWN_GLOBALS`] of one form's module.
    fn own_globals(globals: &mut GlobalSection) {
        for _ in 0..OWN_GLOBALS {
            globals.global(GlobalType { val_type: ValType::I32, mutable: true, shared: false }, &ConstExpr::i32_const(0));
        }
    }
}

/// Compiles `form` through the shared passes and the code generator, as the wasm back end's
/// [`BackendCompile::compile`] does. Its thunk is the program value of the module ([`Compiled::to_value`]); it stores no
/// procedures, and its templates are those of the shared passes. Fails with [`CompileError::NotYet`] if the form uses
/// what this round cannot compile.
///
/// With `into`, the form goes into that builder's module as its next form, and the program value holds no bytes: the
/// module comes from [`Builder::finish`], and the value's `root` counts from that module's table base.
pub fn compile_form<'id, 'gc>(
    mc: &Mutation<'gc>,
    backend: &dyn BackendCompile,
    form: Lowered<'id, 'gc>,
    names: &mut ir::Origins<'gc>,
    unit: Option<&module::Unit<'_, 'gc>>,
    into: Option<&mut Builder>,
) -> Result<ragwort_common_front::Compiled<'gc>, CompileError> {
    let trees = ragwort_common_alloc::Arena::new();
    let pipeline = Pipeline { backend, options: CompilerOptions::DEFAULT };
    let (mut program, snapshots) = pipeline.lower_to_l5(mc, &trees, form, names, unit)?;
    Pipeline::admit_bytes(mc, trees.used(), trees.used())?;
    pipeline.optimize_l5(mc, &mut program);
    let (compiled, values) = if let Some(builder) = into {
        let init = format!("init{}", builder.len());
        let (form, values) = builder.add(mc, &program, &init)?;
        let compiled = Compiled {
            bytes: Vec::new(),
            constants: form.constants,
            table_size: form.table_size,
            root: form.root,
            slots: form.slots,
            cells: form.cells,
        };
        (compiled, values)
    } else {
        compile_with_values(mc, &program)?
    };
    let thunk = compiled.to_value(mc, &values)?;
    let mut templates = Vec::with_capacity(snapshots.len());
    for snapshot in snapshots {
        templates.push(Made { slot: snapshot.slot, inline: snapshot.inline, whole: snapshot.whole });
    }
    Ok(ragwort_common_front::Compiled { thunk, stored: Vec::new(), templates })
}

impl Compiled {
    /// Returns the **program value** of the module, which holds it in the arena that compiled it: an immutable vector of a
    /// mark, the module's bytes as a bytevector, an immutable vector of the constants' values in order, `table_size`,
    /// `root`, `slots` and `cells`. `values` are the constants' values, as the compile made them. The arena charges the
    /// value's memory, and an image keeps it like any other value.
    pub fn to_value<'gc>(&self, mc: &Mutation<'gc>, values: &[Value<'gc>]) -> Result<Value<'gc>, CompileError> {
        let bytes = Bytevectors::new(mc).from_slice(&self.bytes).map_err(|_| CompileError::OutOfMemory)?;
        let vectors = Vectors::new(mc);
        let constants = vectors.immutable_from_slice(values).map_err(|_| CompileError::OutOfMemory)?;
        let mut items = Vec::with_capacity(PROGRAM_ITEMS);
        items.push(Value::fixnum(PROGRAM_MARK).ok_or(CompileError::OutOfMemory)?);
        items.push(bytes.value(mc));
        items.push(constants.value(mc));
        for number in [self.table_size, self.root, self.slots, self.cells] {
            items.push(Value::fixnum(i64::from(number)).ok_or(CompileError::OutOfMemory)?);
        }
        Ok(vectors.immutable_from_slice(&items).map_err(|_| CompileError::OutOfMemory)?.value(mc))
    }

    /// Reads back a program value that [`Compiled::to_value`] made. Returns `None` if `value` is no program value. Each
    /// constant costs compile work again, as when it was compiled.
    pub fn from_value<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Option<Compiled>, CompileError> {
        let Some(vector) = AnyVector::of(value) else { return Ok(None) };
        if vector.len(mc) != PROGRAM_ITEMS || vector.get(mc, 0).and_then(Value::as_fixnum) != Some(PROGRAM_MARK) {
            return Ok(None);
        }
        let Some(bytes) = AnyBytevector::of(program_item(mc, vector, 1)) else { return Ok(None) };
        let Some(values) = AnyVector::of(program_item(mc, vector, 2)) else { return Ok(None) };
        let mut numbers = [0u32; 4];
        for (number, index) in numbers.iter_mut().zip(3..) {
            let Some(found) = program_item(mc, vector, index).as_fixnum().and_then(|found| u32::try_from(found).ok()) else { return Ok(None) };
            *number = found;
        }
        let mut constants = Constants::new();
        for index in 0..values.len(mc) {
            let constant = values.get(mc, index).unwrap_or(Value::FALSE);
            constants.index(mc, constant)?;
        }
        if constants.list.len() != values.len(mc) {
            return Ok(None);
        }
        let [table_size, root, slots, cells] = numbers;
        Ok(Some(Compiled { bytes: bytes.to_vec(mc), constants: constants.list, table_size, root, slots, cells }))
    }
}

/// Returns the Wasm parameters of a function's entry: `this`, then up to `PARAMS_MAX` argument parameters.
/// Functions with a rest list or more than `PARAMS_MAX` parameters receive the trailing arguments as a list in the last
/// parameter (`ABI.md`, section 4.16).
pub(super) fn entry_params(function: &l5::Function<'_, '_>) -> usize {
    let wanted = function.params.len() + usize::from(function.rest.is_some());
    1 + wanted.min(PARAMS_MAX as usize)
}

/// Returns whether a function's last Wasm parameter receives trailing arguments as a Scheme list.
pub(super) fn is_listed(function: &l5::Function<'_, '_>) -> bool {
    function.rest.is_some() || function.params.len() > PARAMS_MAX as usize
}

/// Fails with [`CompileError::NotYet`] if `function` uses what this round cannot compile.
fn check(function: &l5::Function<'_, '_>) -> Result<(), CompileError> {
    for block in function.blocks.iter() {
        for inst in block.insts.iter() {
            match inst {
                Inst::Const(..)
                | Inst::Upvalue(..)
                | Inst::Closures { .. }
                | Inst::Call { .. }
                | Inst::Take { .. }
                | Inst::Caught { .. }
                | Inst::Pin { .. }
                | Inst::Store { .. } => {}
                Inst::Prim { prim, spread, .. } => check_prim(prim, *spread, false)?,
            }
        }
        match &block.end {
            End::Jump(..)
            | End::Branch { .. }
            | End::Return(_)
            | End::ReturnAll(_)
            | End::Switch { .. }
            | End::TailCall { .. }
            | End::Guard { .. } => {}
            End::TailPrim { prim, spread, .. } => check_prim(prim, *spread, true)?,
        }
    }
    Ok(())
}

/// Fails with [`CompileError::NotYet`] if `prim` is an operation that this round cannot compile.
fn check_prim(prim: &Prim, spread: bool, tail: bool) -> Result<(), CompileError> {
    match prim {
        Prim::Intrinsic(Intrinsic::Values) => {
            if !tail && spread {
                Err(CompileError::NotYet("a spread values call"))
            } else {
                Ok(())
            }
        }
        Prim::Intrinsic(_) => {
            if tail {
                Err(CompileError::NotYet("an operation in tail position"))
            } else {
                Ok(())
            }
        }
        Prim::Slot(..) => {
            if spread {
                Err(CompileError::NotYet("a spread slot operation"))
            } else if tail {
                Err(CompileError::NotYet("an operation in tail position"))
            } else {
                Ok(())
            }
        }
        Prim::Machine(_) => {
            if spread {
                Err(CompileError::NotYet("a spread machine operation"))
            } else if tail {
                Err(CompileError::NotYet("a machine operation in tail position"))
            } else {
                Ok(())
            }
        }
        Prim::Request(Request::Apply | Request::KeywordApply | Request::Resume | Request::Yield) => Ok(()),
        Prim::Request(
            Request::Raise
            | Request::WithMark
            | Request::CallCc
            | Request::CallEc
            | Request::CallOneShot
            | Request::Receive
            | Request::Collect
            | Request::ResumeError
            | Request::Close
            | Request::Reset,
        ) => {
            if spread {
                Err(CompileError::NotYet("a spread request"))
            } else {
                Ok(())
            }
        }
        Prim::Request(_) => Err(CompileError::NotYet("a request")),
        Prim::Host { .. } => Err(CompileError::NotYet("a host call")),
    }
}

/// The module's `init(root)`: returns 0 if the runtime's layout stamp differs from the module's, else stores the
/// runtime's addresses and the byte offset of root slot `root`, which holds the program vector, asks for the module's
/// `cells` inline table-read cells, registers the form's guards, and returns 1. Returns 2 if the runtime refused the cells.
fn init_function(convention: Convention, plan: &Plan, cells: u32, guards: &[(u32, u32, u32)]) -> Function {
    let convention = convention.with_scratch(1);
    let mut function = Function::new(Scratch::LOCALS);
    let mut code = function.instructions();
    convention.paths.stamp_matches(&mut code);
    code.i32_eqz().if_(wasm_encoder::BlockType::Empty).i32_const(0).return_().end();
    convention.load(&mut code);
    code.call(Extra::RootWindow.index()).global_set(plan.roots);
    code.local_get(0).i32_const(8).i32_mul().global_set(plan.program);
    if cells > 0 {
        convention.paths.hint_cells(&mut code, cells, plan.cells);
        code.global_get(plan.cells).i32_eqz().if_(wasm_encoder::BlockType::Empty).i32_const(2).return_().end();
    }
    for &(resume_slot, catch_slot, winders_slot) in guards {
        convention.table_index(&mut code, resume_slot);
        convention.table_index(&mut code, catch_slot);
        code.i32_const(winders_slot as i32);
        convention.call_runtime(&mut code, crate::Control::AddGuard);
        code.drop();
    }
    code.i32_const(1).end();
    function
}

/// Emits a raise of `fault` from a resume function, restoring `record` as `Window.frame` first if the continuation node
/// is inside a guard so `gc_raise_fault` lands in that guard instead of skipping it.
fn resume_raise(convention: Convention, code: &mut wasm_encoder::InstructionSink<'_>, guarded: bool, fault: Fault) {
    if guarded {
        let frame_memarg = MemArg {
            offset: u64::from(WINDOW_FRAME),
            align: 2,
            target: MemArgTarget::Memory(convention.paths.memory),
            ordering: None,
        };
        code.global_get(convention.paths.window).local_get(0).i32_store(frame_memarg);
    }
    convention.raise_fault(code, fault);
}

/// The resume function of head `node` of function `index`: validates/unpacks the returned value (for call continuations),
/// reloads the head's saved values from the record, lowers `sp` to it, and tail-calls the head's region function.
fn resume_function(convention: Convention, plan: &Plan, function: &l5::Function<'_, '_>, flow: &Flow, index: usize, node: u32) -> Function {
    let resume = flow.nodes[node as usize].resume;
    let live_count = flow.live_in[node as usize].len() as u32;
    let guarded = function.blocks[flow.nodes[node as usize].block as usize].guard.is_some();
    match resume {
        Resume::Pause | Resume::Caught => {
            let mut wasm = Function::new([]);
            let mut code = wasm.instructions();
            let count = if node == 0 {
                entry_params(function)
            } else {
                flow.node_params(function, node).len() + flow.live_in[node as usize].len()
            };
            for slot in 0..count as u32 {
                convention.record_value(&mut code, 0, RECORD_HEADER_SLOTS + slot);
            }
            convention.lower_sp(&mut code, 0);
            code.return_call(plan.regions[index][&node]);
            code.end();
            wasm
        }
        Resume::Single { pass_all } => {
            let convention = convention.with_scratch(2);
            let mut wasm = Function::new(Scratch::LOCALS);
            let mut code = wasm.instructions();
            if !pass_all {
                code.local_get(1).i64_const(Value::VALUES.to_bits() as i64).i64_eq().if_(BlockType::Empty);
                resume_raise(convention, &mut code, guarded, Fault::ValueCount);
                code.end();
            }
            code.local_get(1);
            for slot in 0..live_count {
                convention.record_value(&mut code, 0, RECORD_HEADER_SLOTS + slot);
            }
            convention.lower_sp(&mut code, 0);
            code.return_call(plan.regions[index][&node]);
            code.end();
            wasm
        }
        Resume::Collect => {
            let convention = convention.with_scratch(2);
            let list_local = 7u32;
            let mut locals = Scratch::LOCALS.to_vec();
            locals.push((1, ValType::I64));
            let mut wasm = Function::new(locals);
            let mut code = wasm.instructions();
            code.local_get(1);
            convention.call_runtime(&mut code, crate::Control::ValuesList);
            code.local_set(list_local);
            convention.raise_on_error(&mut code, list_local);
            code.local_get(list_local);
            for slot in 0..live_count {
                convention.record_value(&mut code, 0, RECORD_HEADER_SLOTS + slot);
            }
            convention.lower_sp(&mut code, 0);
            code.return_call(plan.regions[index][&node]);
            code.end();
            wasm
        }
        Resume::Take { count } => {
            let convention = convention.with_scratch(2);
            let list_local = 7u32;
            let first_val = 8u32;
            let mut locals = Scratch::LOCALS.to_vec();
            if count >= 2 {
                locals.push((1 + count as u32, ValType::I64));
            }
            let mut wasm = Function::new(locals);
            let mut code = wasm.instructions();
            let values_memarg = MemArg {
                offset: u64::from(WINDOW_VALUES),
                align: 3,
                target: MemArgTarget::Memory(convention.paths.memory),
                ordering: None,
            };
            match count {
                0 => {
                    code.local_get(1).i64_const(Value::VALUES.to_bits() as i64).i64_ne().if_(BlockType::Empty);
                    resume_raise(convention, &mut code, guarded, Fault::Arity);
                    code.end();
                    code.global_get(convention.paths.window).i64_load(values_memarg).i64_const(Value::NULL.to_bits() as i64).i64_ne().if_(BlockType::Empty);
                    resume_raise(convention, &mut code, guarded, Fault::Arity);
                    code.end();
                }
                1 => {
                    code.local_get(1).i64_const(Value::VALUES.to_bits() as i64).i64_eq().if_(BlockType::Empty);
                    resume_raise(convention, &mut code, guarded, Fault::Arity);
                    code.end();
                    code.local_get(1);
                }
                _ => {
                    code.local_get(1).i64_const(Value::VALUES.to_bits() as i64).i64_ne().if_(BlockType::Empty);
                    resume_raise(convention, &mut code, guarded, Fault::Arity);
                    code.end();
                    code.global_get(convention.paths.window).i64_load(values_memarg).local_set(list_local);
                    for i in 0..count as u32 {
                        convention.paths.is_pair(&mut code, list_local);
                        code.i32_eqz().if_(BlockType::Empty);
                        resume_raise(convention, &mut code, guarded, Fault::Arity);
                        code.end();
                        convention.paths.car(&mut code, list_local);
                        code.local_set(first_val + i);
                        convention.paths.cdr(&mut code, list_local);
                        code.local_set(list_local);
                    }
                    code.local_get(list_local).i64_const(Value::NULL.to_bits() as i64).i64_ne().if_(BlockType::Empty);
                    resume_raise(convention, &mut code, guarded, Fault::Arity);
                    code.end();
                    for i in 0..count as u32 {
                        code.local_get(first_val + i);
                    }
                }
            }
            for slot in 0..live_count {
                convention.record_value(&mut code, 0, RECORD_HEADER_SLOTS + slot);
            }
            convention.lower_sp(&mut code, 0);
            code.return_call(plan.regions[index][&node]);
            code.end();
            wasm
        }
    }
}

/// A guard catch shim `(record: i32, raised: i64) -> i64`: reloads `handler_live` from their positions in `saved_live`
/// in `record`, lowers `sp` to `record`, and tail-calls `handler_region` with `(raised, handler_live...)`.
fn catch_function(convention: Convention, handler_region: u32, saved_live: &[l5::Val], handler_live: &[l5::Val]) -> Function {
    let mut wasm = Function::new([]);
    let mut code = wasm.instructions();
    code.local_get(1);
    for &value in handler_live {
        if let Some(pos) = saved_live.iter().position(|&saved| saved == value) {
            convention.record_value(&mut code, 0, RECORD_HEADER_SLOTS + pos as u32);
        }
    }
    convention.lower_sp(&mut code, 0);
    code.return_call(handler_region);
    code.end();
    wasm
}

/// Shared continuation shim for `Request::Receive`: reads `consumer` from slot `RECORD_HEADER_SLOTS`, lowers `sp`,
/// converts the producer's return value(s) to a list via `gc_values_list`, and tail-calls `gc_apply(consumer, list)`.
fn receive_resume_function(convention: Convention) -> Function {
    let convention = convention.with_scratch(2);
    let consumer = 7u32;
    let list = 8u32;
    let mut locals = Scratch::LOCALS.to_vec();
    locals.push((2, ValType::I64));
    let mut wasm = Function::new(locals);
    let mut code = wasm.instructions();
    convention.record_value(&mut code, 0, RECORD_HEADER_SLOTS);
    code.local_set(consumer);
    convention.lower_sp(&mut code, 0);
    code.local_get(1);
    convention.call_runtime(&mut code, crate::Control::ValuesList);
    code.local_set(list);
    convention.raise_on_error(&mut code, list);
    code.local_get(consumer).local_get(list);
    convention.control_call(&mut code, crate::Control::Apply);
    code.end();
    wasm
}

/// Shared continuation shim for tail `Request::Collect`: lowers `sp`, converts the producer's return value(s) to a list
/// via `gc_values_list`, and returns that list to the caller's record.
fn collect_tail_resume_function(convention: Convention) -> Function {
    let convention = convention.with_scratch(2);
    let list = 7u32;
    let mut locals = Scratch::LOCALS.to_vec();
    locals.push((1, ValType::I64));
    let mut wasm = Function::new(locals);
    let mut code = wasm.instructions();
    convention.lower_sp(&mut code, 0);
    code.local_get(1);
    convention.call_runtime(&mut code, crate::Control::ValuesList);
    code.local_set(list);
    convention.raise_on_error(&mut code, list);
    convention.return_value(&mut code, list);
    code.end();
    wasm
}

/// Fails with [`CompileError::TooLarge`] if a function needs more than [`MAX_LOCALS`] locals.
fn check_locals(count: usize) -> Result<(), CompileError> {
    if count > MAX_LOCALS {
        return Err(CompileError::TooLarge);
    }
    Ok(())
}
