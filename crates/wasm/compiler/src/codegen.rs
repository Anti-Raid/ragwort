//! The code generator: L5 to a module of compiled code. See `ABI.md`, section 4.18.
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
use ragwort_common_types::vector::{AnyVector, Vectors};
use ragwort_common_core::{Fault, Request};
use ragwort_common_core::objects::{self, Common, ModuleFields, StructFields, StructTypeFields, SyntaxPatternFields, SyntaxTemplateFields};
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
    StackSpread,
}

impl Extra {
    const ALL: [Extra; 11] = [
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
            Extra::StackSpread => &[ValType::I32],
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
            Extra::ClosureSet | Extra::RootWindow | Extra::ApplySpread | Extra::SetWinders | Extra::StackSpread => &[ValType::I32],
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
    /// library's own vector, so it sees later stores. See `ABI.md`, section 4.18.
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
}

impl<'gc> Constants<'gc> {
    fn new(live: bool) -> Constants<'gc> {
        Constants { live, list: Vec::new(), values: Vec::new(), index_of: HashMap::new() }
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
            Part::Constant(self.index_of.get(&bits).copied().unwrap_or(0))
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
            Object::Common(Common::Box(_) | Common::Condition(_) | Common::WeakRef(_) | Common::EphemeronTable(_) | Common::StringBuilder(_) | Common::StringBuffer(_))
            | Object::Unsupported => return Err(CompileError::NotYet("a constant of this kind")),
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
        _ => {}
    }
    Ok(parts)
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
}

/// Compiles `program` to a module. Fails with [`CompileError::NotYet`] if it uses what this round cannot compile.
pub fn compile<'gc>(mc: &Mutation<'gc>, program: &l5::Program<'_, 'gc>) -> Result<Compiled, CompileError> {
    compile_with_values(mc, program, &[], false).map(|(compiled, _values)| compiled)
}

/// Compiles `program` as [`compile`] does, and also returns the value of each constant, in the order of
/// [`Compiled::constants`].
fn compile_with_values<'gc>(
    mc: &Mutation<'gc>,
    program: &l5::Program<'_, 'gc>,
    hosts: &'static [&'static [ragwort_common_core::host::HostDef]],
    live: bool,
) -> Result<(Compiled, Vec<Value<'gc>>), CompileError> {
    let mut builder = if live {
        Builder::live()
    } else {
        Builder::new()
    };
    let (form, values) = builder.add_with_hosts(mc, program, "init", hosts, true)?;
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
/// whether constants are live. Otherwise `live` says it: see [`Builder::live`].
pub fn compile_form<'id, 'gc>(
    mc: &Mutation<'gc>,
    backend: &dyn BackendCompile,
    form: Lowered<'id, 'gc>,
    names: &mut ir::Origins<'gc>,
    unit: Option<&module::Unit<'_, 'gc>>,
    into: Option<&mut Builder>,
    live: bool,
) -> Result<ragwort_common_front::Compiled<'gc>, CompileError> {
    let trees = ragwort_common_alloc::Arena::new();
    let pipeline = Pipeline { backend, options: CompilerOptions::DEFAULT };
    let (mut program, snapshots) = pipeline.lower_to_l5(mc, &trees, form, names, unit)?;
    Pipeline::admit_bytes(mc, trees.used(), trees.used())?;
    pipeline.optimize_l5(mc, &mut program);
    let hosts = unit.map(module::Unit::hosts).unwrap_or(&[]);
    let (compiled, values) = if let Some(builder) = into {
        let init = format!("init{}", builder.len());
        let (form, values) = builder.add_with_hosts(mc, &program, &init, hosts, false)?;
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
        compile_with_values(mc, &program, hosts, live)?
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
        let Some(ProgramValue { bytes, values, table_size, root, slots, cells }) = ProgramValue::of(mc, value) else { return Ok(None) };
        let numbers = [table_size, root, slots, cells];
        let mut constants = Constants::new(false);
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

/// The parts of a program value that [`Compiled::to_value`] made, as they are in the arena: the module's bytes and the
/// constants' values. A loader of code that runs in the arena that compiled it puts the values into the program vector as they
/// are. See [`Builder::live`].
#[derive(Clone, Copy)]
pub struct ProgramValue<'gc> {
    pub bytes: AnyBytevector<'gc>,
    pub values: AnyVector<'gc>,
    pub table_size: u32,
    pub root: u32,
    pub slots: u32,
    pub cells: u32,
}

impl<'gc> ProgramValue<'gc> {
    /// Returns the parts of `value`, or `None` if it is no program value.
    pub fn of(mc: &Mutation<'gc>, value: Value<'gc>) -> Option<Self> {
        let vector = AnyVector::of(value)?;
        if vector.len(mc) != PROGRAM_ITEMS || vector.get(mc, 0).and_then(Value::as_fixnum) != Some(PROGRAM_MARK) {
            return None;
        }
        let bytes = AnyBytevector::of(program_item(mc, vector, 1))?;
        let values = AnyVector::of(program_item(mc, vector, 2))?;
        let mut numbers = [0u32; 4];
        for (number, index) in numbers.iter_mut().zip(3..) {
            *number = program_item(mc, vector, index).as_fixnum().and_then(|found| u32::try_from(found).ok())?;
        }
        let [table_size, root, slots, cells] = numbers;
        Some(ProgramValue { bytes, values, table_size, root, slots, cells })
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
        Prim::Request(Request::DebugInfo | Request::DebugTraceback) => Err(CompileError::NotYet("a request")),
        Prim::Host { .. } => Ok(()),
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
