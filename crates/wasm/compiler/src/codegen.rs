//! The code generator: L5 to a module of compiled code. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
//!
//! Each L5 function becomes one Wasm function for each of its regions (`flow`), and one resume function for each
//! region head, which a pause record names. The first region of a function is its entry: the funcref table holds it at
//! the function's index from the module's table base, so a closure of the function names it. The resume functions follow
//! the entries in the table.
//!
//! A function that makes no continuation call also gets a native variant, which a known caller runs with a plain Wasm
//! `call` (see `known`). What this round cannot compile fails with [`CompileError::NotYet`].

use std::collections::{HashMap, HashSet};

use ragwort_common_compiler::l5::{self, End, Inst};
use ragwort_common_compiler::{CompileError, CompilerOptions, Pipeline, Prim, ir, module};
use ragwort_common_front::{BackendCompile, Lowered, Made};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::bytevector::{AnyBytevector, Bytevectors};
use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::kind::Basic;
use ragwort_common_types::layout::{OBJECT_TAG, TAG_MASK};
use ragwort_common_types::num::{BigFields, ComplexFields, Numbers, RatioFields};
use ragwort_common_types::pair::Pair;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::{Keyword, Symbol};
use ragwort_common_types::syntax::{Syntax, SyntaxPart, SyntaxSpan};
use ragwort_common_types::Wire;
use ragwort_common_types::wire::Writer;
use ragwort_common_types::table::{Shape, Table};
use ragwort_common_types::vector::{AnyVector, Vector, Vectors};
use ragwort_common_core::{Fault, Request};
use ragwort_common_core::objects::{
    self, BoxFields, Common, ConditionFields, EphemeronTableFields, ModuleFields, StringBuilderFields, StructFields, StructTypeFields,
    SyntaxPatternFields, SyntaxTemplateFields, WeakRefFields,
};
use ragwort_common_core::structs::{Structs, TypeFlags};
use ragwort_wasm_layout::objects::{WasmClauses, WasmClausesFields};
use ragwort_wasm_layout::{PARAMS_MAX, RECORD_HEADER_SLOTS, WINDOW_FRAME, WINDOW_VALUES};
use wasm_encoder::{BlockType, ConstExpr, EntityType, Function, GlobalSection, GlobalType, ImportSection, MemArg, MemArgTarget, TypeSection, ValType};

use crate::{Convention, RUNTIME_MODULE, Scratch};

mod builder;
mod flow;
mod function;
mod known;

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
const PROGRAM_ITEMS: usize = 8;

/// The items of a code cell, the shared code of the forms of one module that a compile inside the runtime made. See
/// [`code_cell`].
const CODE_CELL_ITEMS: usize = 3;
/// The item of a code cell that holds the module's bytes, or `#f` until the module is finished.
const CODE_BYTES: usize = 0;
/// The item of a code cell that holds the funcref-table slots of the whole module.
const CODE_TABLE_SIZE: usize = 1;
/// The item of a code cell that holds the link number that the host gave the module, or `#f` until it is linked.
const CODE_LINK: usize = 2;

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
    StackSpread,
    RaiseSite,
    AddSites,
    Debug,
    ErrorWho,
    ErrorTraceback,
}

impl Extra {
    const ALL: [Extra; 16] = [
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
        Extra::StackSpread,
        Extra::RaiseSite,
        Extra::AddSites,
        Extra::Debug,
        Extra::ErrorWho,
        Extra::ErrorTraceback,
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
            Extra::StackSpread => "gc_stack_spread",
            Extra::RaiseSite => "gc_raise_site",
            Extra::AddSites => "gc_add_sites",
            Extra::Debug => "gc_debug",
            Extra::ErrorWho => "gc_error_who",
            Extra::ErrorTraceback => "gc_error_traceback",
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
            Extra::SetWinders | Extra::ErrorIrritants | Extra::ErrorWho | Extra::ErrorTraceback => &[ValType::I64],
            Extra::RaiseSite => &[ValType::I64, ValType::I32],
            Extra::StackSpread => &[ValType::I32],
            Extra::AddSites => &[ValType::I32, ValType::I32, ValType::I32, ValType::I32],
            Extra::Debug => &[ValType::I32, ValType::I32, ValType::I64],
        }
    }

    fn results(self) -> &'static [ValType] {
        match self {
            Extra::MakeCaseClosure
            | Extra::ClosureGet
            | Extra::IntrinsicApply
            | Extra::Running
            | Extra::MakeCoroutine
            | Extra::ErrorIrritants
            | Extra::Debug
            | Extra::ErrorWho
            | Extra::ErrorTraceback => &[ValType::I64],
            Extra::ClosureSet | Extra::RootWindow | Extra::ApplySpread | Extra::SetWinders | Extra::StackSpread | Extra::RaiseSite | Extra::AddSites => {
                &[ValType::I32]
            }
        }
    }

    /// The function index of the import.
    fn index(self) -> u32 {
        Convention::IMPORTED_FUNCTIONS + self as u32
    }
}

/// A module of compiled code and what a host needs to load it. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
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
    /// The inline table-read cells that the module's `init` asks the runtime for. See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.12.
    pub cells: u32,
    /// The form's number `k` in a module of several forms, whose `init` export is `init<k>`, or `None` for a module of one
    /// form, whose export is `init`.
    pub init: Option<u32>,
}

/// A constant that the loader makes in the runtime. Parts that are other constants come earlier in the list.
#[derive(Clone, Debug, PartialEq)]
pub enum Constant {
    String(String),
    /// An interned symbol of this name.
    Symbol(String),
    /// An uninterned symbol with this name and compiler-side identity `id`.
    UninternedSymbol { id: u64, name: String },
    /// An interned keyword (`#:name`).
    Keyword(String),
    /// A flonum that does not fit in a value word.
    Flonum(f64),
    /// An exact bignum: sign and little-endian `u64` magnitude limbs.
    BigInt { negative: bool, limbs: Vec<u64> },
    /// An exact rational (`num / den`).
    Ratio(Part, Part),
    /// A complex number (`re + im*i`).
    Complex(Part, Part),
    /// A bytevector (mutable or immutable).
    Bytevector { bytes: Vec<u8>, immutable: bool },
    Pair(Part, Part),
    /// An immutable vector.
    Vector(Vec<Part>),
    /// A table shape, by its ordered key parts.
    Shape(Vec<Part>),
    /// A table (mutable or frozen), by its `(key, value)` entries.
    Table { entries: Vec<(Part, Part)>, frozen: bool },
    /// A plain struct type descriptor, identified by compiler-side `id` so forms of a module share one runtime type.
    StructType {
        id: u64,
        name: Part,
        parent: Part,
        fields: Vec<Part>,
        field_flags: Vec<u8>,
        flags: u32,
        owner: Part,
        meta: Part,
    },
    /// An enum base type and its variants `(variant_name, field_names, field_flags)`, identified by compiler-side `id`.
    EnumBase {
        id: u64,
        name: Part,
        variants: Vec<(Part, Vec<Part>, Vec<u8>)>,
        fold: bool,
    },
    /// Variant `index` of enum base type `base`.
    EnumVariant { base: Part, index: u32 },
    /// A struct instance of type `kind` with field values `fields`.
    Struct { kind: Part, fields: Vec<Part> },
    /// A `case-lambda` clause table: `(rel_func_offset, encoded_arity)` entries in declaration order.
    Clauses(Vec<(u32, u32)>),
    /// The variables of the library of this name, which the host registered with the runtime. Code reads them through the
    /// library's own vector, so it sees later stores. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
    Module(String),
    /// A scope of syntax objects. Syntax compares scopes by identity, so all forms of a module share the one of compiler-side `id`.
    SyntaxScope { id: u64 },
    /// The metadata of a source without its text: its name, its length and the offsets where its lines start. Shared by `id` as
    /// a scope is.
    SyntaxSource { id: u64, name: Option<Vec<u8>>, size: u32, lines: Vec<u32> },
    /// The scopes of an identifier.
    SyntaxContext(Vec<Part>),
    /// A span `start | end << 32` of `source` in an expansion's history, and the origin before it. Each part is `#f` for none.
    SyntaxOrigin { source: Part, span: u64, parent: Part },
    /// The kind of syntax, as `SyntaxKind::tag` numbers it, its context and its origin.
    SyntaxMeta { kind: u32, context: Part, origin: Part },
    /// A syntax node: its datum, its span of `source`, its metadata, and its binding value.
    Syntax { datum: Part, source: Part, span: u64, meta: Part, binding: Part },
    /// The binding value of an identifier bound to variable `key` of a module: `#(name key)` with the module's name, as the
    /// runtime has no module objects. `free-identifier=?` compares such bindings by their keys.
    ModuleBinding { module: String, key: Part },
    /// A value of the arena that compiled the code, which runs there: the loader takes it as it is. See [`Builder::live`].
    Live,
    /// A pattern of `syntax-case`: its shape as `Wire` writes it, and its items.
    SyntaxPattern { shape: Vec<u8>, items: Vec<Part> },
    /// A template of `syntax`, as a pattern is.
    SyntaxTemplate { shape: Vec<u8>, items: Vec<Part> },
    /// A box that holds the constant `value`. Every run of the code shares it, as on the VM.
    Box(Part),
    /// A weak reference to the constant `target`, or `None` for one whose object died: it gives `#nil`.
    WeakRef(Option<Part>),
    /// An ephemeron table with these keys and values.
    EphemeronTable(Vec<(Part, Part)>),
    /// A string builder that holds this text.
    StringBuilder(String),
    /// A string buffer that holds this text.
    StringBuffer(String),
    /// An error object: its failure as `Wire` writes it, its message, its irritants and its call trace.
    Condition { failure: Vec<u8>, message: Part, irritants: Part, trace: Part },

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
pub fn library_image<'gc>(mc: &Mutation<'gc>, library: ragwort_common_types::gc::Gc<'gc, objects::Module>) -> Result<LibraryImage, CompileError> {
    let name = module_name(mc, library)?;
    let items = library.items(mc);
    let mut constants = Constants::new(false);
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
            // A VM-run library's module slots legitimately hold VM closures and other values that cannot cross arenas.
            Err(CompileError::NotYet(_) | CompileError::InvalidIrFound("VM control or host object in L5 constant")) => {
                parts.push(Part::Bits(Value::UNDEFINED.to_bits()));
            }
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
    Err(CompileError::InvalidIrFound("module constant without a symbol or string name"))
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
    /// Whether values are taken as they are, as [`Constant::Live`]. See [`Builder::live`].
    live: bool,
    list: Vec<Constant>,
    /// The value of each constant, in the order of `list`.
    values: Vec<Value<'gc>>,
    index_of: HashMap<u64, u32>,
    /// The site entry of each place that the form describes, by function index and site number. See
    /// [`Constants::site_entry`].
    sites: HashMap<(usize, u32), Value<'gc>>,
    /// The site entries made so far, by the bits of their items, so places that describe the same levels share one entry.
    entries: HashMap<Vec<u64>, Value<'gc>>,
}

impl<'gc> Constants<'gc> {
    fn new(live: bool) -> Constants<'gc> {
        Constants { live, list: Vec::new(), values: Vec::new(), index_of: HashMap::new(), sites: HashMap::new(), entries: HashMap::new() }
    }

    /// Returns the site entry of site `site` in function number `index` of the program, `function`, making it once.
    /// Site 0 gives the entry of the function's definition.
    fn site_entry(&mut self, mc: &Mutation<'gc>, origins: &ir::Origins<'gc>, index: usize, function: &l5::Function<'_, 'gc>, site: u32) -> Result<Value<'gc>, CompileError> {
        if let Some(&entry) = self.sites.get(&(index, site)) {
            return Ok(entry);
        }
        let items = site_levels(mc, origins, function, site)?;
        let bits: Vec<u64> = items.iter().map(|item| item.to_bits()).collect();
        let entry = match self.entries.get(&bits) {
            Some(&shared) => shared,
            None => {
                let made = Vectors::new(mc).immutable_from_slice(&items).map_err(|_| CompileError::OutOfMemory)?.value(mc);
                self.entries.insert(bits, made);
                made
            }
        };
        self.sites.insert((index, site), entry);
        Ok(entry)
    }

    /// Returns the position of the object `root` in the list, adding it and its parts first.
    fn index(&mut self, mc: &Mutation<'gc>, root: Value<'gc>) -> Result<u32, CompileError> {
        if let Some(found) = self.index_of.get(&root.to_bits()) {
            return Ok(*found);
        }
        if self.live {
            mc.spend_work(CONSTANT_WORK)?;
            let position = u32::try_from(self.list.len()).map_err(|_| CompileError::TooManyConstants)?;
            self.list.push(Constant::Live);
            self.values.push(root);
            self.index_of.insert(root.to_bits(), position);
            return Ok(position);
        }
        // Parts go first, with an explicit stack. An entry is opened when its parts are pushed, and added once they are
        // all in the list. A part that is open is its own ancestor: a cycle. Each cycle is cut at one edge from an object
        // that the loader can write after making it: that part then refers to a constant later in the list, which the loader
        // writes once it has made every constant (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18). An object whose constant is made before such a
        // part exists is made again at the end, so its constant names the part's position.
        let mut stack = vec![(root, false)];
        let mut open: HashSet<u64> = HashSet::new();
        let mut cuts: HashSet<(u64, u64)> = HashSet::new();
        let mut owners: Vec<u64> = Vec::new();
        let mut later: Vec<Value<'gc>> = Vec::new();
        loop {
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
                let mut unwound = false;
                for part in parts_of(mc, value)? {
                    let part_bits = part.to_bits();
                    if !is_object(part_bits) || self.index_of.contains_key(&part_bits) || cuts.contains(&(bits, part_bits)) {
                        continue;
                    }
                    if !open.contains(&part_bits) {
                        stack.push((part, false));
                        continue;
                    }
                    if fillable(mc, value, part) {
                        cuts.insert((bits, part_bits));
                        owners.push(bits);
                        continue;
                    }
                    // The edge from `value` cannot be written later, so the cycle is cut at the nearest edge of the open path
                    // from `part` that can. Everything opened after that edge's owner is closed again and comes back later.
                    let path: Vec<usize> = (0..stack.len()).filter(|&at| stack[at].1).collect();
                    let from = path.iter().position(|&at| stack[at].0.to_bits() == part_bits).ok_or(CompileError::InvalidIrFound("a cycle's start is not open"))?;
                    let mut cut = None;
                    for step in (from..path.len()).rev() {
                        let owner = stack[path[step]].0;
                        let child = match path.get(step + 1) {
                            Some(&next) => stack[next].0,
                            None => part,
                        };
                        if fillable(mc, owner, child) {
                            cut = Some((path[step], owner, child));
                            break;
                        }
                    }
                    let Some((at, owner, child)) = cut else {
                        return Err(CompileError::InvalidIrFound("a cycle through no object that the loader can write"));
                    };
                    cuts.insert((owner.to_bits(), child.to_bits()));
                    owners.push(owner.to_bits());
                    later.push(child);
                    for (entry, entry_opened) in stack.drain(at..) {
                        if entry_opened {
                            open.remove(&entry.to_bits());
                        }
                    }
                    stack.push((owner, false));
                    unwound = true;
                    break;
                }
                if unwound {
                    continue;
                }
            }
            match later.pop() {
                Some(next) => stack.push((next, false)),
                None => break,
            }
        }
        // The owners of cut edges are made again: every part has a position now.
        let mut remade: HashSet<u64> = HashSet::new();
        for owner in owners {
            if !remade.insert(owner) {
                continue;
            }
            let position = self.index_of.get(&owner).copied().ok_or(CompileError::InvalidIrFound("a filled constant missing"))?;
            let value = self.values[position as usize];
            self.list[position as usize] = self.constant(mc, value)?;
        }
        self.index_of.get(&root.to_bits()).copied().ok_or(CompileError::InvalidIrFound("constant root missing after indexing"))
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
            // A part not made yet is a cycle's, which the list's end fills: see `Constants::index`.
            match self.index_of.get(&bits) {
                Some(&position) => Part::Constant(position),
                None => Part::Bits(Value::VOID.to_bits()),
            }
        } else {
            Part::Bits(bits)
        }
    }

    /// Returns the constant for `value`, whose parts are in the list already.
    fn constant(&self, mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Constant, CompileError> {
        let none = Part::Bits(Value::FALSE.to_bits());
        let span = |span: SyntaxSpan<'gc>| (span.source().map_or(none, |source| self.part(source.value(mc))), u64::from(span.start()) | u64::from(span.end()) << 32);
        Ok(match Object::of(mc, value) {
            Object::Flonum(double) => Constant::Flonum(double),
            Object::Number(Numbers::Big(big)) => {
                let count = big.digits(mc) as usize;
                mc.spend_work((count as u64).saturating_mul(ITEM_WORK))?;
                let limbs = big.items(mc).words().iter().take(count).map(|cell| cell.get()).collect();
                Constant::BigInt { negative: big.negative(mc), limbs }
            }
            Object::Number(Numbers::Ratio(ratio)) => Constant::Ratio(self.part(ratio.num(mc)), self.part(ratio.den(mc))),
            Object::Number(Numbers::Complex(complex)) => Constant::Complex(self.part(complex.re(mc)), self.part(complex.im(mc))),
            Object::String => {
                let strings = Strings::new(mc);
                let string = strings.string(value).ok_or(CompileError::InvalidIrFound("a string constant that is no string"))?;
                let text = string::to_string(&strings, string);
                mc.spend_work(text.len() as u64)?;
                Constant::String(text)
            }
            Object::Symbol(symbol) => {
                let name = string::to_string(&Strings::new(mc), symbol.name(mc));
                mc.spend_work(name.len() as u64)?;
                if symbol.is_interned(mc) {
                    Constant::Symbol(name)
                } else {
                    Constant::UninternedSymbol { id: symbol.unique_number(mc).unwrap_or(value.to_bits()), name }
                }
            }
            Object::Keyword(keyword) => {
                let name = string::to_string(&Strings::new(mc), keyword.symbol(mc).name(mc));
                mc.spend_work(name.len() as u64)?;
                Constant::Keyword(name)
            }
            Object::Pair(pair) => Constant::Pair(self.part(pair.head(mc)), self.part(pair.tail(mc))),
            Object::Vector(vector) => {
                mc.spend_work((vector.len(mc) as u64).saturating_mul(ITEM_WORK))?;
                let mut items = Vec::with_capacity(vector.len(mc));
                for index in 0..vector.len(mc) {
                    let item = vector.get(mc, index).ok_or(CompileError::InvalidIrFound("vector constant item out of bounds"))?;
                    items.push(self.part(item));
                }
                Constant::Vector(items)
            }
            Object::ModuleBinding(module, key) => {
                let name = module_name(mc, module)?;
                mc.spend_work(name.len() as u64)?;
                Constant::ModuleBinding { module: name, key: self.part(key) }
            }
            Object::Bytevector(bytevector) => {
                let bytes = bytevector.to_vec(mc);
                mc.spend_work(bytes.len() as u64)?;
                Constant::Bytevector { bytes, immutable: Bytevectors::new(mc).mutable(value).is_none() }
            }
            Object::Shape(shape) => {
                let len = shape.len(mc);
                mc.spend_work((len as u64).saturating_mul(ITEM_WORK))?;
                let mut keys = Vec::with_capacity(len);
                for index in 0..len {
                    let key = shape.key(mc, index).ok_or(CompileError::InvalidIrFound("table shape key out of bounds"))?;
                    keys.push(self.part(key));
                }
                Constant::Shape(keys)
            }
            Object::Table(table) => {
                let mut entries = Vec::new();
                for (key, val) in table.entries(mc).map_err(|_| CompileError::OutOfMemory)? {
                    mc.spend_work(2 * ITEM_WORK)?;
                    entries.push((self.part(key), self.part(val)));
                }
                Constant::Table { entries, frozen: table.is_frozen(mc) }
            }
            Object::Clauses(clauses) => {
                let items = clauses.items(mc);
                mc.spend_work((items.len() as u64).saturating_mul(ITEM_WORK))?;
                Constant::Clauses((0..items.len()).map(|index| items.get(index)).map(|packed| (packed as u32, (packed >> 32) as u32)).collect())
            }
            Object::Syntax(syntax) => {
                let (source, span) = span(syntax.span(mc));
                let meta = syntax.metadata(mc).map_or(none, |meta| self.part(meta.value(mc)));
                let binding = syntax.binding(mc).map_or(none, |binding| self.part(binding));
                Constant::Syntax { datum: self.part(syntax.datum(mc)), source, span, meta, binding }
            }
            Object::SyntaxPart(SyntaxPart::Scope(_)) => Constant::SyntaxScope { id: value.to_bits() },
            Object::SyntaxPart(SyntaxPart::Source(source)) => {
                let lines = source.line_starts(mc).to_vec();
                let name = source.name(mc).map(|name| name.bytes(mc).to_vec());
                mc.spend_work((lines.len() + name.as_ref().map_or(0, Vec::len)) as u64)?;
                let size = u32::try_from(source.byte_len(mc)).map_err(|_| CompileError::TooLarge)?;
                Constant::SyntaxSource { id: value.to_bits(), name, size, lines }
            }
            Object::SyntaxPart(SyntaxPart::Context(context)) => Constant::SyntaxContext(context.scopes(mc).map(|scope| self.part(scope.value())).collect()),
            Object::SyntaxPart(SyntaxPart::Origin(origin)) => {
                let (source, span) = span(origin.span(mc));
                let parent = origin.parent(mc).map_or(none, |parent| self.part(parent.value(mc)));
                Constant::SyntaxOrigin { source, span, parent }
            }
            Object::SyntaxPart(SyntaxPart::Meta(meta)) => {
                let kind = meta.kind(mc).ok_or(CompileError::InvalidIrFound("syntax metadata of no kind"))?.tag();
                let context = meta.context(mc).map_or(none, |context| self.part(context.value(mc)));
                let origin = meta.origin(mc).map_or(none, |origin| self.part(origin.value(mc)));
                Constant::SyntaxMeta { kind, context, origin }
            }
            Object::Common(Common::SyntaxPattern(pattern)) => {
                let shape = pattern.shape(mc).ok_or(CompileError::InvalidIrFound("a pattern without a shape"))?;
                let items = pattern.items(mc);
                Constant::SyntaxPattern { shape: self.wire(mc, &**shape)?, items: (0..items.len()).map(|index| self.part(items.get(index))).collect() }
            }
            Object::Common(Common::SyntaxTemplate(template)) => {
                let shape = template.shape(mc).ok_or(CompileError::InvalidIrFound("a template without a shape"))?;
                let items = template.items(mc);
                Constant::SyntaxTemplate { shape: self.wire(mc, &**shape)?, items: (0..items.len()).map(|index| self.part(items.get(index))).collect() }
            }
            Object::Common(Common::StructType(st)) => self.struct_type(mc, value, st)?,
            Object::Common(Common::Struct(inst)) => {
                let kind = inst.kind(mc).ok_or(CompileError::InvalidIrFound("struct instance missing struct type"))?;
                let items = inst.items(mc);
                mc.spend_work((items.len() as u64).saturating_mul(ITEM_WORK))?;
                Constant::Struct { kind: self.part(Value::object(mc, kind)), fields: (0..items.len()).map(|index| self.part(items.get(index))).collect() }
            }
            Object::Common(Common::Module(module)) => {
                let name = module_name(mc, module)?;
                mc.spend_work(name.len() as u64)?;
                Constant::Module(name)
            }
            Object::Common(Common::Box(made)) => Constant::Box(self.part(made.value(mc))),
            Object::Common(Common::WeakRef(weak)) => match weak.target(mc) {
                (Some(target), _) => Constant::WeakRef(Some(self.part(target))),
                (None, objects::HELD) => Constant::WeakRef(None),
                (None, _) => Constant::WeakRef(Some(self.part(weak.value(mc)))),
            },
            Object::Common(Common::EphemeronTable(table)) => {
                let mut entries = Vec::new();
                if let Some(head) = table.table(mc) {
                    for (key, entry) in ragwort_common_types::gc::table::Table::<ragwort_common_types::gc::table::Ephemerons>::of(head).entries(mc) {
                        mc.spend_work(ITEM_WORK)?;
                        entries.push((self.part(key), self.part(entry)));
                    }
                }
                Constant::EphemeronTable(entries)
            }
            Object::Common(Common::StringBuilder(builder)) => {
                let builders = ragwort_common_core::builder::Builders(mc);
                let length = builder.written(mc) as usize;
                let text = builders.builder_to_string(builder, length, &mut CompileWork).map_err(fault_error)?;
                Constant::StringBuilder(self.text_of(mc, text)?)
            }
            Object::Common(Common::StringBuffer(buffer)) => {
                let text = ragwort_common_core::builder::Builders(mc).buffer_to_string(buffer, &mut CompileWork).map_err(fault_error)?;
                Constant::StringBuffer(self.text_of(mc, text)?)
            }
            Object::Common(Common::Condition(condition)) => {
                let failure = condition.failure(mc).ok_or(CompileError::InvalidIrFound("an error object without a failure"))?;
                Constant::Condition {
                    failure: self.wire(mc, failure)?,
                    message: self.part(condition.message(mc)),
                    irritants: self.part(condition.irritants(mc)),
                    trace: self.part(condition.trace(mc)),
                }
            }
            Object::Unsupported => return Err(CompileError::InvalidIrFound("a string cursor in L5 constant")),
            // 3D syntax is not allowed by the expander, so VM control/host objects (procedures, continuations,
            // coroutines, externals, etc.) should never appear in L5 constants.
            Object::Common(Common::Printer(_)) | Object::Other => {
                return Err(CompileError::InvalidIrFound("VM control or host object in L5 constant"));
            }
        })
    }

    /// Returns the constant for the struct type `st`, the value `value`: a variant of an enum, an enum, or a plain struct type.
    fn struct_type(&self, mc: &Mutation<'gc>, value: Value<'gc>, st: Gc<'gc, objects::StructType>) -> Result<Constant, CompileError> {
        if let Some((base, index)) = Structs(mc).variant_of(st) {
            return Ok(Constant::EnumVariant { base: self.part(Value::object(mc, base)), index: index as u32 });
        }
        if let Some(variants_vec) = AnyVector::of(st.variants(mc)) {
            let count = variants_vec.len(mc);
            mc.spend_work((count as u64).saturating_mul(ITEM_WORK))?;
            let mut variants = Vec::with_capacity(count);
            let mut fold = false;
            for i in 0..count {
                let v = variants_vec
                    .get(mc, i)
                    .and_then(|val| val.downcast::<objects::StructType>(mc))
                    .ok_or(CompileError::InvalidIrFound("enum variant entry is not a struct type"))?;
                if i == 0 {
                    fold = TypeFlags::from_bits_truncate(v.flags(mc)).contains(TypeFlags::FOLD_CONST);
                }
                let v_names = AnyVector::of(v.names(mc)).ok_or(CompileError::InvalidIrFound("enum variant field names is not a vector"))?;
                let v_flags = AnyBytevector::of(v.field_flags(mc)).ok_or(CompileError::InvalidIrFound("enum variant field flags is not a bytevector"))?;
                let n_fields = v.fields(mc) as usize;
                let mut field_names = Vec::with_capacity(n_fields);
                let mut field_flags = Vec::with_capacity(n_fields);
                for f in 0..n_fields {
                    let fname = v_names.get(mc, f).ok_or(CompileError::InvalidIrFound("enum variant field name out of bounds"))?;
                    field_names.push(self.part(fname));
                    field_flags.push(v_flags.get(mc, f).unwrap_or(0));
                }
                variants.push((self.part(v.name(mc)), field_names, field_flags));
            }
            return Ok(Constant::EnumBase { id: value.to_bits(), name: self.part(st.name(mc)), variants, fold });
        }
        let supers = st.items(mc);
        let parent_val = if !supers.is_empty() { supers.get(supers.len() - 1) } else { Value::FALSE };
        let parent_fields = parent_val.downcast::<objects::StructType>(mc).map_or(0, |p| p.fields(mc) as usize);
        let total_fields = st.fields(mc) as usize;
        let names_vec = AnyVector::of(st.names(mc)).ok_or(CompileError::InvalidIrFound("struct type field names is not a vector"))?;
        let flags_bv = AnyBytevector::of(st.field_flags(mc)).ok_or(CompileError::InvalidIrFound("struct type field flags is not a bytevector"))?;
        let mut fields = Vec::with_capacity(total_fields.saturating_sub(parent_fields));
        let mut field_flags = Vec::with_capacity(total_fields.saturating_sub(parent_fields));
        for f in parent_fields..total_fields {
            let fname = names_vec.get(mc, f).ok_or(CompileError::InvalidIrFound("struct type field name out of bounds"))?;
            fields.push(self.part(fname));
            field_flags.push(flags_bv.get(mc, f).unwrap_or(0));
        }
        Ok(Constant::StructType {
            id: value.to_bits(),
            name: self.part(st.name(mc)),
            parent: self.part(parent_val),
            fields,
            field_flags,
            flags: st.flags(mc),
            owner: self.part(st.owner(mc)),
            meta: self.part(st.meta(mc)),
        })
    }

    /// Returns the bytes that `Wire` writes for `shape`, charging compile work for each.
    /// Returns the text of the string `value`, charging compile work for it.
    fn text_of(&self, mc: &Mutation<'gc>, value: Value<'gc>) -> Result<String, CompileError> {
        let strings = Strings::new(mc);
        let string = strings.string(value).ok_or(CompileError::InvalidIrFound("the text of a builder is no string"))?;
        let text = string::to_string(&strings, string);
        mc.spend_work(text.len() as u64)?;
        Ok(text)
    }

    fn wire(&self, mc: &Mutation<'gc>, shape: &impl Wire) -> Result<Vec<u8>, CompileError> {
        let mut writer = Writer::new();
        shape.write(&mut writer);
        let bytes = writer.finish();
        mc.spend_work(bytes.len() as u64)?;
        Ok(bytes)
    }
}

/// What the value of a constant is. [`Object::of`] finds it from the value's tag and type number, with a `match` for each group
/// of types, so [`Constants::constant`] and [`parts_of`] each take a value apart with one `match`.
#[derive(Clone, Copy)]
enum Object<'gc> {
    Flonum(f64),
    Number(Numbers<'gc>),
    String,
    Symbol(Symbol<'gc>),
    Keyword(Keyword<'gc>),
    Pair(Pair<'gc>),
    Vector(AnyVector<'gc>),
    /// The binding value `#(module key)` of an identifier bound to a module's variable, where `module` is a module object.
    ModuleBinding(Gc<'gc, objects::Module>, Value<'gc>),
    Bytevector(AnyBytevector<'gc>),
    Table(Table<'gc>),
    Shape(Shape<'gc>),
    Clauses(Gc<'gc, WasmClauses>),
    Syntax(Syntax<'gc>),
    SyntaxPart(SyntaxPart<'gc>),
    /// An object of a type that every back end has.
    Common(Common<'gc>),
    /// A kind of value that no constant holds yet.
    Unsupported,
    /// Anything else, such as a procedure, which no constant holds.
    Other,
}

impl<'gc> Object<'gc> {
    fn of(mc: &Mutation<'gc>, value: Value<'gc>) -> Object<'gc> {
        let found = match Basic::of(value) {
            Basic::Number if value.is_flonum() => value.as_flonum(mc).map(Object::Flonum),
            Basic::Number => Numbers::of(value).map(Object::Number),
            Basic::String => Some(Object::String),
            Basic::Symbol => Symbol::of(value).map(Object::Symbol),
            Basic::Keyword => Keyword::of(value).map(Object::Keyword),
            Basic::Pair => Pair::of(value).map(Object::Pair),
            Basic::Vector => match module_binding(mc, value) {
                Some((module, key)) => Some(Object::ModuleBinding(module, key)),
                None => AnyVector::of(value).map(Object::Vector),
            },
            Basic::Bytevector => AnyBytevector::of(value).map(Object::Bytevector),
            Basic::Table => Table::of(value).map(Object::Table),
            Basic::Syntax => Syntax::of(value).map(Object::Syntax),
            Basic::StringCursor => Some(Object::Unsupported),
            Basic::Other => Common::of(value)
                .map(Object::Common)
                .or_else(|| SyntaxPart::of(value).map(Object::SyntaxPart))
                .or_else(|| Shape::of(value).map(Object::Shape))
                .or_else(|| value.downcast::<WasmClauses>(mc).map(Object::Clauses)),
            _ => None,
        };
        found.unwrap_or(Object::Other)
    }
}

/// Returns item `index` of the program value `vector`, or `#f` past its end.
fn program_item<'gc>(mc: &Mutation<'gc>, vector: AnyVector<'gc>, index: usize) -> Value<'gc> {
    vector.get(mc, index).unwrap_or(Value::FALSE)
}

/// Returns the module and the key of `value` if it is the binding value of an identifier bound to a module's variable:
/// `#(module key)`, where `module` is a module object.
fn module_binding<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Option<(Gc<'gc, objects::Module>, Value<'gc>)> {
    let vector = AnyVector::of(value).filter(|vector| vector.len(mc) == 2)?;
    Some((vector.get(mc, 0)?.downcast::<objects::Module>(mc)?, vector.get(mc, 1)?))
}

/// Returns the values that the constant of `value` refers to, which go into the list before it.
fn parts_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Vec<Value<'gc>>, CompileError> {
    let mut parts = Vec::new();
    match Object::of(mc, value) {
        Object::Pair(pair) => {
            mc.spend_work(2 * ITEM_WORK)?;
            parts.extend([pair.head(mc), pair.tail(mc)]);
        }
        Object::Vector(vector) => {
            mc.spend_work((vector.len(mc) as u64).saturating_mul(ITEM_WORK))?;
            parts.extend((0..vector.len(mc)).filter_map(|index| vector.get(mc, index)));
        }
        Object::ModuleBinding(_, key) => {
            mc.spend_work(ITEM_WORK)?;
            parts.push(key);
        }
        Object::Number(Numbers::Ratio(ratio)) => {
            mc.spend_work(2 * ITEM_WORK)?;
            parts.extend([ratio.num(mc), ratio.den(mc)]);
        }
        Object::Number(Numbers::Complex(complex)) => {
            mc.spend_work(2 * ITEM_WORK)?;
            parts.extend([complex.re(mc), complex.im(mc)]);
        }
        Object::Shape(shape) => {
            let len = shape.len(mc);
            mc.spend_work((len as u64).saturating_mul(ITEM_WORK))?;
            parts.extend((0..len).filter_map(|index| shape.key(mc, index)));
        }
        Object::Table(table) => {
            for (key, val) in table.entries(mc).map_err(|_| CompileError::OutOfMemory)? {
                mc.spend_work(2 * ITEM_WORK)?;
                parts.extend([key, val]);
            }
        }
        Object::Syntax(syntax) => {
            parts.push(syntax.datum(mc));
            parts.extend(syntax.span(mc).source().map(|source| source.value(mc)));
            parts.extend(syntax.metadata(mc).map(|meta| meta.value(mc)));
            parts.extend(syntax.binding(mc));
        }
        Object::SyntaxPart(SyntaxPart::Context(context)) => {
            mc.spend_work((context.scopes(mc).len() as u64).saturating_mul(ITEM_WORK))?;
            parts.extend(context.scopes(mc).map(|scope| scope.value()));
        }
        Object::SyntaxPart(SyntaxPart::Origin(origin)) => {
            parts.extend(origin.span(mc).source().map(|source| source.value(mc)));
            parts.extend(origin.parent(mc).map(|parent| parent.value(mc)));
        }
        Object::SyntaxPart(SyntaxPart::Meta(meta)) => {
            parts.extend(meta.context(mc).map(|context| context.value(mc)));
            parts.extend(meta.origin(mc).map(|origin| origin.value(mc)));
        }
        Object::Common(Common::SyntaxPattern(pattern)) => {
            let items = pattern.items(mc);
            mc.spend_work((items.len() as u64).saturating_mul(ITEM_WORK))?;
            parts.extend((0..items.len()).map(|index| items.get(index)));
        }
        Object::Common(Common::SyntaxTemplate(template)) => {
            let items = template.items(mc);
            mc.spend_work((items.len() as u64).saturating_mul(ITEM_WORK))?;
            parts.extend((0..items.len()).map(|index| items.get(index)));
        }
        Object::Common(Common::StructType(st)) => struct_type_parts(mc, st, &mut parts)?,
        Object::Common(Common::Struct(inst)) => {
            parts.extend(inst.kind(mc).map(|kind| Value::object(mc, kind)));
            let items = inst.items(mc);
            mc.spend_work((items.len() as u64).saturating_mul(ITEM_WORK))?;
            parts.extend((0..items.len()).map(|index| items.get(index)));
        }
        Object::Common(Common::Box(made)) => parts.push(made.value(mc)),
        Object::Common(Common::WeakRef(weak)) => match weak.target(mc) {
            (Some(target), _) => parts.push(target),
            (None, _) => parts.push(weak.value(mc)),
        },
        Object::Common(Common::EphemeronTable(table)) => {
            if let Some(head) = table.table(mc) {
                for (key, entry) in ragwort_common_types::gc::table::Table::<ragwort_common_types::gc::table::Ephemerons>::of(head).entries(mc) {
                    mc.spend_work(ITEM_WORK)?;
                    parts.extend([key, entry]);
                }
            }
        }
        Object::Common(Common::Condition(condition)) => parts.extend([condition.message(mc), condition.irritants(mc), condition.trace(mc)]),
        _ => {}
    }
    Ok(parts)
}

/// Returns whether the loader can write the part `part` of constant `value` after making it: an item of a vector, the value
/// of a box, a key or value of a table or ephemeron table, a field of a struct, or the metadata of a struct type. Every cycle
/// passes through one, as only those objects change after they are made.
fn fillable<'gc>(mc: &Mutation<'gc>, value: Value<'gc>, part: Value<'gc>) -> bool {
    match Object::of(mc, value) {
        Object::Vector(_) | Object::Table(_) | Object::Common(Common::Box(_) | Common::EphemeronTable(_)) => true,
        Object::Common(Common::Struct(inst)) => {
            let items = inst.items(mc);
            (0..items.len()).any(|index| items.get(index).to_bits() == part.to_bits())
        }
        Object::Common(Common::StructType(st)) => Structs(mc).variant_of(st).is_none() && st.meta(mc).to_bits() == part.to_bits(),
        _ => false,
    }
}

/// Charges the work of reading a string builder or buffer at compile time to the compile's allowance.
struct CompileWork;

impl ragwort_common_core::builder::Meter for CompileWork {
    fn spend_work(&mut self, mc: &Mutation<'_>, work: u64) -> Result<(), Fault> {
        Ok(mc.spend_work(work)?)
    }
}

/// Returns the compile error for a fault of compile-time work.
fn fault_error(fault: Fault) -> CompileError {
    if fault == Fault::OutOfFuel {
        CompileError::OutOfFuel
    } else {
        CompileError::OutOfMemory
    }
}

/// Adds the parts of the struct type `st` to `parts`: an enum variant's enum, an enum's names, or a plain type's name, parent,
/// owner, meta table and field names.
fn struct_type_parts<'gc>(mc: &Mutation<'gc>, st: Gc<'gc, objects::StructType>, parts: &mut Vec<Value<'gc>>) -> Result<(), CompileError> {
    if let Some((base, _)) = Structs(mc).variant_of(st) {
        mc.spend_work(ITEM_WORK)?;
        parts.push(Value::object(mc, base));
    } else if let Some(variants_vec) = AnyVector::of(st.variants(mc)) {
        parts.push(st.name(mc));
        for i in 0..variants_vec.len(mc) {
            mc.spend_work(ITEM_WORK)?;
            if let Some(v) = variants_vec.get(mc, i).and_then(|val| val.downcast::<objects::StructType>(mc)) {
                parts.push(v.name(mc));
                if let Some(v_names) = AnyVector::of(v.names(mc)) {
                    parts.extend((0..v.fields(mc) as usize).filter_map(|f| v_names.get(mc, f)));
                }
            }
        }
    } else {
        parts.push(st.name(mc));
        let supers = st.items(mc);
        let parent_val = if !supers.is_empty() { supers.get(supers.len() - 1) } else { Value::FALSE };
        parts.extend([parent_val, st.owner(mc), st.meta(mc)]);
        let parent_fields = parent_val.downcast::<objects::StructType>(mc).map_or(0, |p| p.fields(mc) as usize);
        if let Some(names_vec) = AnyVector::of(st.names(mc)) {
            for f in parent_fields..st.fields(mc) as usize {
                mc.spend_work(ITEM_WORK)?;
                parts.extend(names_vec.get(mc, f));
            }
        }
    }
    Ok(())
}

/// The units of compile work that each level of a site entry costs.
const LEVEL_WORK: u64 = 16;

/// Returns the items of the site entry of site `site` in `function`: the procedures inlined there, innermost first, then
/// `function` itself, each as its name, source, offset and arity. See `ragwort_wasm_gc::coroutines::records::debug` and `docs/wasm-abi/compiled-programs-and-loading.md`,
/// section 4.21. The positions follow the bytecode back end's tables, so tracebacks match.
fn site_levels<'gc>(mc: &Mutation<'gc>, origins: &ir::Origins<'gc>, function: &l5::Function<'_, 'gc>, site: u32) -> Result<Vec<Value<'gc>>, CompileError> {
    let described = function.id.map(|id| origins.get(id)).unwrap_or_default();
    // The code of a top-level form has no lambda ID. Its name is void, so that a traceback can tell it apart from a procedure.
    let name = match function.id {
        Some(_) => described.name.unwrap_or(Value::FALSE),
        None => Value::VOID,
    };
    let (own_source, own_offset) = described.at.map_or((Value::FALSE, 0), |at| (at.source, at.offset));
    let mut items = Vec::new();
    let (mut source, mut offset) = (own_source, own_offset);
    if let Some(found) = origins.sites.get(site) {
        (source, offset) = (found.at.source, found.at.offset);
        let mut inlined = found.inlined;
        // An inlined call has a higher number than the call that encloses it. A scope that breaks this rule ends the walk.
        while let Some(scope) = (inlined as usize).checked_sub(1).and_then(|at| origins.sites.inlined.get(at)).copied() {
            mc.spend_work(LEVEL_WORK)?;
            items.extend([scope.name, source, fixnum(i64::from(offset))?, fixnum(-1)?]);
            match origins.sites.get(scope.call) {
                Some(call) if call.inlined < inlined => {
                    (source, offset, inlined) = (call.at.source, call.at.offset, call.inlined);
                }
                _ => {
                    (source, offset) = (own_source, own_offset);
                    break;
                }
            }
        }
    }
    let count = i64::try_from(function.params.len()).map_err(|_| CompileError::TooLarge)?;
    let rest = i64::from(function.rest.is_some());
    items.extend([name, source, fixnum(i64::from(offset))?, fixnum(count << 1 | rest)?]);
    mc.spend_work(LEVEL_WORK)?;
    Ok(items)
}

/// Returns the fixnum `number`.
fn fixnum<'gc>(number: i64) -> Result<Value<'gc>, CompileError> {
    Value::fixnum(number).ok_or(CompileError::TooLarge)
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
    /// Maps a host call index to its typed `ragwort.host/<name>` import `(func_index, fixed_arity)`, if declared.
    typed_hosts: HashMap<u16, (u32, u32)>,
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
    /// The callees that call sites know.
    known: known::Known,
    /// For each L5 function that is native, the Wasm function index of its native variant.
    natives: Vec<Option<u32>>,
    /// The Wasm function index of the module's raise helper ([`raise_function`]), which raise sites outside a guard
    /// tail-call.
    raise: u32,
}

/// Compiles `program` to a module. Fails with [`CompileError::NotYet`] if it uses what this round cannot compile.
pub fn compile<'gc>(mc: &Mutation<'gc>, program: &l5::Program<'_, 'gc>) -> Result<Compiled, CompileError> {
    compile_with_values(mc, program, &ir::Origins::default(), &[], false).map(|(compiled, _values)| compiled)
}

/// Compiles `program` as [`compile`] does, and also returns the value of each constant, in the order of
/// [`Compiled::constants`].
fn compile_with_values<'gc>(
    mc: &Mutation<'gc>,
    program: &l5::Program<'_, 'gc>,
    origins: &ir::Origins<'gc>,
    hosts: &'static [&'static [ragwort_common_core::host::HostDef]],
    live: bool,
) -> Result<(Compiled, Vec<Value<'gc>>), CompileError> {
    let mut builder = if live {
        Builder::live()
    } else {
        Builder::new()
    };
    let (form, values) = builder.add_with_hosts(mc, program, origins, "init", hosts, true)?;
    let linked = builder.finish();
    let compiled = Compiled {
        bytes: linked.bytes,
        constants: form.constants,
        table_size: linked.table_size,
        root: form.root,
        slots: form.slots,
        cells: form.cells,
        init: None,
    };
    Ok((compiled, values))
}

/// The most fixed arguments of a host call that uses a typed `ragwort.host/<name>` import.
pub(super) const MAX_FLAT_HOST: u32 = 8;

/// The import module for untyped `ragwort.host_call`.
const HOST_CALL_MODULE: &str = "ragwort";

/// The import module for typed `ragwort.host/<name>` imports.
pub(super) const TYPED_HOST_MODULE: &str = "ragwort.host";

/// The type index of `ragwort.host_call: (i32, i32, i32) -> i32`.
const HOST_CALL_TYPE: u32 = Convention::DECLARED_TYPES + Extra::ALL.len() as u32;

/// The function index of `ragwort.host_call`.
pub(super) const HOST_CALL_IMPORT: u32 = Convention::IMPORTED_FUNCTIONS + Extra::ALL.len() as u32;

/// The type of a module's `init`. Typed host-call types and region types follow it.
const INIT_TYPE: u32 = HOST_CALL_TYPE + 1;

/// The index of a module's first own function (before any typed host imports).
const FIRST_OWN: u32 = HOST_CALL_IMPORT + 1;

/// The globals that each module of a form declares after the convention's: `roots`, `program` and `cells` of [`Plan`].
const OWN_GLOBALS: u32 = 3;

/// The sections that every module of compiled code starts with: the convention's types, imports and globals, the
/// imports of [`Extra`], `ragwort.host_call`, and the type of `init`.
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
        types.ty().function([ValType::I32, ValType::I32, ValType::I32], [ValType::I32]);
        imports.import(HOST_CALL_MODULE, "host_call", EntityType::Function(HOST_CALL_TYPE));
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
/// module comes from [`Builder::finish`], and the value's `root` counts from that module's table base. The builder says then
/// whether constants are live. Otherwise `live` says it: see [`Builder::live`]. With a [`Joining::cell`], the program value
/// holds that code cell, which gets the module's bytes when the builder finishes.
pub fn compile_form<'id, 'gc>(
    mc: &Mutation<'gc>,
    backend: &dyn BackendCompile,
    form: Lowered<'id, 'gc>,
    names: &mut ir::Origins<'gc>,
    unit: Option<&module::Unit<'_, 'gc>>,
    into: Option<Joining<'_, 'gc>>,
    live: bool,
) -> Result<ragwort_common_front::Compiled<'gc>, CompileError> {
    let trees = ragwort_common_alloc::Arena::new();
    let pipeline = Pipeline { backend, options: CompilerOptions::DEFAULT };
    let (mut program, snapshots) = pipeline.lower_to_l5(mc, &trees, form, names, unit)?;
    Pipeline::admit_bytes(mc, trees.used(), trees.used())?;
    pipeline.optimize_l5(mc, &mut program);
    let hosts = unit.map(module::Unit::hosts).unwrap_or(&[]);
    let mut cell = None;
    let (compiled, mut values) = if let Some(Joining { builder, cell: joined }) = into {
        let number = u32::try_from(builder.len()).map_err(|_| CompileError::TooLarge)?;
        let init = format!("init{number}");
        let (form, values) = builder.add_with_hosts(mc, &program, names, &init, hosts, false)?;
        let compiled = Compiled {
            bytes: Vec::new(),
            constants: form.constants,
            table_size: form.table_size,
            root: form.root,
            slots: form.slots,
            cells: form.cells,
            init: Some(number),
        };
        cell = joined;
        (compiled, values)
    } else {
        compile_with_values(mc, &program, names, hosts, live)?
    };
    // In the runtime's own arena, a template's constants go after the form's, so the template finds them in its procedure's
    // program vector (`BackendCompile::template_pool`). A host-side compile reads imports by slot and keeps only templates
    // without constants.
    let mut templates = Vec::with_capacity(snapshots.len());
    for snapshot in snapshots {
        let mut inline = snapshot.inline;
        if live && !snapshot.constants.is_empty() {
            let mut pool = Vec::with_capacity(snapshot.constants.len());
            for constant in snapshot.constants {
                // Constant `i` of the form is item `PROGRAM_CONSTANTS + i` of its program vector.
                let item = values.len().checked_add(ragwort_wasm_layout::PROGRAM_CONSTANTS as usize).ok_or(CompileError::TooLarge)?;
                pool.push(u32::try_from(item).map_err(|_| CompileError::TooLarge)?);
                values.push(constant);
            }
            inline.pool = pool.into();
        }
        templates.push(Made { slot: snapshot.slot, inline, whole: snapshot.whole });
    }
    let thunk = match cell {
        Some(cell) => compiled.to_shared_value(mc, &values, cell)?,
        None => compiled.to_value(mc, &values)?,
    };
    Ok(ragwort_common_front::Compiled { thunk, stored: Vec::new(), templates })
}

impl Compiled {
    /// Returns the **program value** of the module, which holds it in the arena that compiled it: an immutable vector of a
    /// mark, the module's bytes as a bytevector, an immutable vector of the constants' values in order, `table_size`,
    /// `root`, `slots`, `cells` and `init` (`-1` for `None`). `values` are the constants' values, as the compile made them.
    /// The arena charges the value's memory, and an image keeps it like any other value.
    pub fn to_value<'gc>(&self, mc: &Mutation<'gc>, values: &[Value<'gc>]) -> Result<Value<'gc>, CompileError> {
        let bytes = Bytevectors::new(mc).from_slice(&self.bytes).map_err(|_| CompileError::OutOfMemory)?;
        self.program_value(mc, values, bytes.value(mc))
    }

    /// Returns the program value of a form of a module that several forms share, as [`Compiled::to_value`] does, but with the
    /// code cell `cell` ([`code_cell`]) where the bytes go. Every form of the module holds the same cell.
    pub fn to_shared_value<'gc>(&self, mc: &Mutation<'gc>, values: &[Value<'gc>], cell: Value<'gc>) -> Result<Value<'gc>, CompileError> {
        self.program_value(mc, values, cell)
    }

    /// Makes the program value whose item for the code is `code`.
    fn program_value<'gc>(&self, mc: &Mutation<'gc>, values: &[Value<'gc>], code: Value<'gc>) -> Result<Value<'gc>, CompileError> {
        let vectors = Vectors::new(mc);
        let constants = vectors.immutable_from_slice(values).map_err(|_| CompileError::OutOfMemory)?;
        let mut items = Vec::with_capacity(PROGRAM_ITEMS);
        items.push(Value::fixnum(PROGRAM_MARK).ok_or(CompileError::OutOfMemory)?);
        items.push(code);
        items.push(constants.value(mc));
        for number in [self.table_size, self.root, self.slots, self.cells] {
            items.push(Value::fixnum(i64::from(number)).ok_or(CompileError::OutOfMemory)?);
        }
        let init = match self.init {
            Some(number) => i64::from(number),
            None => -1,
        };
        items.push(Value::fixnum(init).ok_or(CompileError::OutOfMemory)?);
        Ok(vectors.immutable_from_slice(&items).map_err(|_| CompileError::OutOfMemory)?.value(mc))
    }

    /// Reads back a program value that [`Compiled::to_value`] made. Returns `None` if `value` is no program value. Each
    /// constant costs compile work again, as when it was compiled.
    pub fn from_value<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Option<Compiled>, CompileError> {
        let Some(ProgramValue { code, values, table_size, root, slots, cells, init }) = ProgramValue::of(mc, value) else { return Ok(None) };
        // A form of a shared module is no program of its own to load.
        let ProgramCode::Own(bytes) = code else { return Ok(None) };
        let numbers = [table_size, root, slots, cells];
        // Every value has its position before any constant is made, so a cycle's part refers to a later one, as it did.
        let mut constants = Constants::new(false);
        for index in 0..values.len(mc) {
            let constant = values.get(mc, index).unwrap_or(Value::FALSE);
            if !is_object(constant.to_bits()) {
                return Ok(None);
            }
            constants.index_of.insert(constant.to_bits(), index as u32);
        }
        for index in 0..values.len(mc) {
            let constant = values.get(mc, index).unwrap_or(Value::FALSE);
            mc.spend_work(CONSTANT_WORK)?;
            constants.list.push(constants.constant(mc, constant)?);
        }
        let [table_size, root, slots, cells] = numbers;
        Ok(Some(Compiled { bytes: bytes.to_vec(mc), constants: constants.list, table_size, root, slots, cells, init }))
    }
}

/// The parts of a program value that [`Compiled::to_value`] made, as they are in the arena: the module's bytes and the
/// constants' values. A loader of code that runs in the arena that compiled it puts the values into the program vector as they
/// are. See [`Builder::live`].
#[derive(Clone, Copy)]
pub struct ProgramValue<'gc> {
    pub code: ProgramCode<'gc>,
    pub values: AnyVector<'gc>,
    pub table_size: u32,
    pub root: u32,
    pub slots: u32,
    pub cells: u32,
    /// As [`Compiled::init`].
    pub init: Option<u32>,
}

/// Where the code of a program value is.
#[derive(Clone, Copy)]
pub enum ProgramCode<'gc> {
    /// The bytes of a module of its own.
    Own(AnyBytevector<'gc>),
    /// The code cell of a module that several forms share ([`code_cell`]).
    Shared(Vector<'gc>),
}

impl<'gc> ProgramValue<'gc> {
    /// Returns the parts of `value`, or `None` if it is no program value.
    pub fn of(mc: &Mutation<'gc>, value: Value<'gc>) -> Option<Self> {
        let vector = AnyVector::of(value)?;
        if vector.len(mc) != PROGRAM_ITEMS || vector.get(mc, 0).and_then(Value::as_fixnum) != Some(PROGRAM_MARK) {
            return None;
        }
        let code_item = program_item(mc, vector, 1);
        let code = if let Some(bytes) = AnyBytevector::of(code_item) {
            ProgramCode::Own(bytes)
        } else {
            let cell = Vector::of(code_item).filter(|cell| cell.items(mc).len() == CODE_CELL_ITEMS)?;
            ProgramCode::Shared(cell)
        };
        let values = AnyVector::of(program_item(mc, vector, 2))?;
        let mut numbers = [0u32; 4];
        for (number, index) in numbers.iter_mut().zip(3..) {
            *number = program_item(mc, vector, index).as_fixnum().and_then(|found| u32::try_from(found).ok())?;
        }
        let [table_size, root, slots, cells] = numbers;
        let init_number = program_item(mc, vector, 7).as_fixnum()?;
        let init = if init_number < 0 {
            None
        } else {
            Some(u32::try_from(init_number).ok()?)
        };
        Some(ProgramValue { code, values, table_size, root, slots, cells, init })
    }

    /// Returns the bytes of the program's module, or `None` while the module of a shared cell is not finished.
    pub fn bytes(&self, mc: &Mutation<'gc>) -> Option<AnyBytevector<'gc>> {
        match self.code {
            ProgramCode::Own(bytes) => Some(bytes),
            ProgramCode::Shared(cell) => AnyBytevector::of(cell.items(mc).get(CODE_BYTES)),
        }
    }

    /// Returns the funcref-table slots of the program's whole module.
    pub fn module_table_size(&self, mc: &Mutation<'gc>) -> Option<u32> {
        match self.code {
            ProgramCode::Own(_) => Some(self.table_size),
            ProgramCode::Shared(cell) => cell.items(mc).get(CODE_TABLE_SIZE).as_fixnum().and_then(|found| u32::try_from(found).ok()),
        }
    }

    /// Returns the link number that the host recorded for the program's shared module, if it linked it.
    pub fn link(&self, mc: &Mutation<'gc>) -> Option<u32> {
        match self.code {
            ProgramCode::Own(_) => None,
            ProgramCode::Shared(cell) => cell.items(mc).get(CODE_LINK).as_fixnum().and_then(|found| u32::try_from(found).ok()),
        }
    }

    /// Records `link` as the link number of the program's shared module. Returns `false` for a module of its own, which has
    /// no link number.
    pub fn set_link(&self, mc: &Mutation<'gc>, link: u32) -> bool {
        let ProgramCode::Shared(cell) = self.code else { return false };
        match Value::fixnum(i64::from(link)) {
            Some(number) => {
                cell.items(mc).set(mc, CODE_LINK, number);
                true
            }
            None => false,
        }
    }
}

/// Returns a new **code cell**: a mutable vector of `#f` for the bytes, `0` for the table size and `#f` for the link number.
/// The forms that a [`Builder`] takes share it, and [`fill_code_cell`] puts their module into it when the builder finishes.
pub fn code_cell<'gc>(mc: &Mutation<'gc>) -> Result<Value<'gc>, CompileError> {
    let items = [Value::FALSE, Value::fixnum(0).ok_or(CompileError::OutOfMemory)?, Value::FALSE];
    Ok(Vectors::new(mc).from_slice(&items).map_err(|_| CompileError::OutOfMemory)?.value(mc))
}

/// Puts the module that a builder finished into `cell`: its `bytes` and its `table_size`. Fails with
/// [`CompileError::OutOfMemory`] if `cell` is no code cell or the bytes do not fit.
pub fn fill_code_cell<'gc>(mc: &Mutation<'gc>, cell: Value<'gc>, bytes: &[u8], table_size: u32) -> Result<(), CompileError> {
    let cell = Vector::of(cell).filter(|cell| cell.items(mc).len() == CODE_CELL_ITEMS).ok_or(CompileError::OutOfMemory)?;
    let made = Bytevectors::new(mc).from_slice(bytes).map_err(|_| CompileError::OutOfMemory)?;
    let items = cell.items(mc);
    items.set(mc, CODE_BYTES, made.value(mc));
    items.set(mc, CODE_TABLE_SIZE, Value::fixnum(i64::from(table_size)).ok_or(CompileError::OutOfMemory)?);
    Ok(())
}

/// A builder that [`compile_form`] adds a form to, and the code cell that the form's program value holds, if any.
pub struct Joining<'b, 'gc> {
    pub builder: &'b mut Builder,
    pub cell: Option<Value<'gc>>,
}

/// Returns the Wasm parameters of a function's entry: `this`, then up to `PARAMS_MAX` argument parameters.
/// Functions with a rest list or more than `PARAMS_MAX` parameters receive the trailing arguments as a list in the last
/// parameter (`docs/wasm-abi/coroutines-records-and-calls.md`, section 4.16).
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
        Prim::Intrinsic(Intrinsic::Values) => Ok(()),
        Prim::Intrinsic(Intrinsic::ModuleRef) => {
            if spread {
                Err(CompileError::InvalidIrFound("a spread module-ref"))
            } else if tail {
                Err(CompileError::InvalidIrFound("an intrinsic in tail position"))
            } else {
                Ok(())
            }
        }
        Prim::Intrinsic(_) => {
            if tail {
                Err(CompileError::InvalidIrFound("an intrinsic in tail position"))
            } else {
                Ok(())
            }
        }
        Prim::Slot(..) => {
            if spread {
                Err(CompileError::InvalidIrFound("a spread slot operation"))
            } else if tail {
                Err(CompileError::InvalidIrFound("a slot operation in tail position"))
            } else {
                Ok(())
            }
        }
        Prim::Machine(_) => {
            if spread {
                Err(CompileError::InvalidIrFound("a spread machine operation"))
            } else if tail {
                Err(CompileError::InvalidIrFound("a machine operation in tail position"))
            } else {
                Ok(())
            }
        }
        Prim::Request(Request::Apply | Request::Resume | Request::Yield) => Ok(()),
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
                // The expander rejects these in `rg/req/apply`, and no pass makes a spread call of one.
                Err(CompileError::InvalidIrFound("a spread request that cannot be spread"))
            } else {
                Ok(())
            }
        }
        // L5 lowers `take-values` to `Inst::Take`, so it never reaches here as a primitive.
        Prim::Request(Request::Take) => Err(CompileError::InvalidIrFound("a take-values request primitive")),
        Prim::Request(Request::DebugInfo | Request::DebugTraceback) => Ok(()),
        Prim::Host { .. } => Ok(()),
    }
}

/// The module's `init(root)`: returns 0 if the runtime's layout stamp differs from the module's, else stores the
/// runtime's addresses and the byte offset of root slot `root`, which holds the program vector, asks for the module's
/// `cells` inline table-read cells, registers the form's guards and its sites vector, and returns 1. Returns 2 if the runtime
/// refused the cells.
fn init_function(convention: Convention, plan: &Plan, cells: u32, guards: &[(u32, u32, u32)], sites: (u32, u32), setup: u32) -> Function {
    let convention = convention.with_scratch(1);
    // After the scratch locals, one `i64` for the program vector.
    let program = 1 + Scratch::LOCALS[0].0 + Scratch::LOCALS[1].0;
    let mut function = Function::new([Scratch::LOCALS[0], Scratch::LOCALS[1], (1, ValType::I64)]);
    let mut code = function.instructions();
    code.local_get(0).call(setup).i32_eqz().if_(wasm_encoder::BlockType::Empty).i32_const(0).return_().end();
    code.call(Extra::RootWindow.index()).global_set(plan.roots);
    code.local_get(0).i32_const(8).i32_mul().global_set(plan.program);
    // The regions read the program vector's items with plain loads, so its type and length are checked once, here: it must
    // be a vector with the sites vector, the last item that the code reads.
    let roots = MemArg { offset: 0, align: 2, target: MemArgTarget::Memory(convention.paths.memory), ordering: None };
    let value = MemArg { offset: 0, align: 3, target: MemArgTarget::Memory(convention.paths.memory), ordering: None };
    code.global_get(plan.roots).i32_load(roots).global_get(plan.program).i32_add().i64_load(value).local_set(program);
    convention.paths.is_vector_object(&mut code, program);
    code.i32_eqz().if_(wasm_encoder::BlockType::Empty).i32_const(3).return_().end();
    convention.paths.vector_count(&mut code, program);
    code.i32_const(sites.1 as i32).i32_le_u().if_(wasm_encoder::BlockType::Empty).i32_const(3).return_().end();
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
    let (len, item) = sites;
    convention.table_index(&mut code, plan.table);
    code.i32_const(len as i32).local_get(0).i32_const(item as i32).call(Extra::AddSites.index()).drop();
    code.i32_const(1).end();
    function
}

/// The setup that every form of a module shares, which each form's `init` calls first: it checks the layout stamp, returning
/// `0` if it differs, and reads the runtime's addresses into the module's globals, returning `1`. It takes `init`'s argument,
/// unused, so it has `init`'s type.
pub(super) fn setup_function(convention: Convention) -> Function {
    let mut function = Function::new([]);
    let mut code = function.instructions();
    convention.paths.stamp_matches(&mut code);
    code.i32_eqz().if_(wasm_encoder::BlockType::Empty).i32_const(0).return_().end();
    convention.load(&mut code);
    code.i32_const(1).end();
    function
}

/// The status argument of the raise helper that says to raise the status in the last-error word. A status that a site
/// raises itself is a fault's (`-(kind + 2)`) or a runtime status, so it is never this.
pub(super) const READ_LAST_ERROR: i64 = i64::MIN;

/// The raise helper that every form of a module shares: raise sites outside a guard tail-call it with the program vector,
/// the item of their site entry (`-1` for none) and the status to raise ([`READ_LAST_ERROR`] to read the last-error word). It gives the
/// runtime the site, raises the status and returns into the record that the raise lands in, as the code at each site did.
/// Its parameters are three `i64`s and its result an `i64`, the type of a region function of three parameters.
pub(super) fn raise_function(convention: Convention) -> Function {
    // The parameters, then an `i32` for the status, then the scratch locals.
    let status = 3;
    let convention = convention.with_scratch(4);
    let mut function = Function::new([(1, ValType::I32), Scratch::LOCALS[0], Scratch::LOCALS[1]]);
    let mut code = function.instructions();
    // The status is read first: every export call, `gc_raise_site` too, clears the last-error word.
    code.local_get(2).i64_const(READ_LAST_ERROR).i64_eq().if_(BlockType::Result(ValType::I32));
    convention.paths.last_error(&mut code);
    code.else_().local_get(2).i32_wrap_i64().end().local_set(status);
    code.local_get(1).i64_const(0).i64_ge_s().if_(BlockType::Empty);
    code.local_get(0).local_get(1).i32_wrap_i64().call(Extra::RaiseSite.index()).drop();
    code.end();
    code.local_get(status);
    convention.control_call(&mut code, crate::Control::RaiseFault);
    code.unreachable().end();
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
