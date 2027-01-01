//! The code generator: L5 to a module of compiled code. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
//!
//! Each L5 function becomes one Wasm function for each of its regions (`flow`), and one resume function for each
//! region head, which a pause record names. The first region of a function is its entry: the funcref table holds it at
//! the function's index from the module's table base, so a closure of the function names it. The resume functions follow
//! the entries in the table.
//!
//! A function that makes no continuation call also gets a native variant, which a known caller runs with a plain Wasm
//! `call` (see `known`). Its entry only calls the variant, and callers that do not know it find the variant by its table slot. Code that breaks an invariant of the compiler fails with [`CompileError::InvalidIrFound`].

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use crate::passes::l5::{self, End, Inst};
use crate::passes::{CompileError, Pipeline, Prim, ir, module};
use crate::front::{Lowered, Made};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::bytevector::{AnyBytevector, Bytevectors};
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::layout::{OBJECT_TAG, TAG_MASK};
use ragwort_common_types::vector::{AnyVector, Vector, Vectors};
use ragwort_common_core::Fault;
use crate::front::Request;
use ragwort_wasm_inline::{Import, MAX_SHARED_VALUES};
use ragwort_wasm_layout::objects::{WasmClauses, WasmClausesFields};
use ragwort_wasm_layout::{PARAMS_MAX, RECORD_HEADER_SLOTS, WINDOW_FRAME, WINDOW_SP};
use wasm_encoder::{BlockType, ConstExpr, EntityType, Function, GlobalSection, GlobalType, ImportSection, MemArg, MemArgTarget, TypeSection, ValType};

use crate::compiler::OpenModule;
use crate::wasm::{Convention, RUNTIME_MODULE, Scratch};

mod builder;
mod floats;
mod flow;
mod function;
mod known;
mod locals;
mod views;

use flow::{Stop, Flow, Resume};
pub use builder::Builder;

#[cfg(test)]
#[path = "tests/codegen.rs"]
mod tests;

/// The most parameters of a region function. A region whose head has more live values fails with
/// [`CompileError::TooLarge`].
const MAX_REGION_PARAMS: usize = 1000;

/// The most bytes of code of one Wasm function, past which a compile fails with [`CompileError::TooLarge`]. The engine compiles
/// the function outside the arena's budget and takes about 400 bytes of memory for each byte. [`Flow::of`] cuts large functions,
/// so only one with a very large instruction comes near.
const MAX_FUNCTION_BYTES: usize = 256 << 10;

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
    RootWindow,
    SetWinders,
    Running,
    MakeCoroutine,
    MakeTaggedCoroutine,
    CopyResumption,
    OwnResumption,
    ErrorIrritants,
    RaiseSite,
    AddSites,
    Debug,
    ErrorWho,
    ErrorTraceback,
    CaughtTrace,
}

impl Extra {
    const ALL: [Extra; 16] = [
        Extra::MakeCaseClosure,
        Extra::ClosureSet,
        Extra::RootWindow,
        Extra::SetWinders,
        Extra::Running,
        Extra::MakeCoroutine,
        Extra::MakeTaggedCoroutine,
        Extra::CopyResumption,
        Extra::OwnResumption,
        Extra::ErrorIrritants,
        Extra::RaiseSite,
        Extra::AddSites,
        Extra::Debug,
        Extra::ErrorWho,
        Extra::ErrorTraceback,
        Extra::CaughtTrace,
    ];

    fn name(self) -> &'static str {
        match self {
            Extra::MakeCaseClosure => "gcc_make_case_closure",
            Extra::ClosureSet => "gcc_closure_set",
            Extra::RootWindow => "gc_root_window",
            Extra::SetWinders => "gcc_set_winders",
            Extra::Running => "gcc_running",
            Extra::MakeCoroutine => "gc_make_coroutine",
            Extra::MakeTaggedCoroutine => "gcc_make_tagged_coroutine",
            Extra::CopyResumption => "gcc_copy_resumption",
            Extra::OwnResumption => "gcc_own_resumption",
            Extra::ErrorIrritants => "gc_error_irritants",
            Extra::RaiseSite => "gcc_raise_site",
            Extra::AddSites => "gcc_add_sites",
            Extra::Debug => "gcc_debug",
            Extra::ErrorWho => "gcc_error_who",
            Extra::ErrorTraceback => "gcc_error_traceback",
            Extra::CaughtTrace => "gcc_caught_trace",
        }
    }

    fn params(self) -> &'static [ValType] {
        match self {
            Extra::MakeCaseClosure => &[ValType::I32, ValType::I64, ValType::I32],
            Extra::ClosureSet => &[ValType::I64, ValType::I32, ValType::I64],
            Extra::MakeCoroutine => &[ValType::I64, ValType::I32],
            Extra::MakeTaggedCoroutine => &[ValType::I64, ValType::I64],
            Extra::RootWindow | Extra::Running | Extra::CaughtTrace => &[],
            Extra::SetWinders | Extra::CopyResumption | Extra::OwnResumption | Extra::ErrorIrritants | Extra::ErrorWho | Extra::ErrorTraceback => &[ValType::I64],
            Extra::RaiseSite => &[ValType::I64, ValType::I32],
            Extra::AddSites => &[ValType::I32, ValType::I32, ValType::I32, ValType::I32, ValType::I32],
            Extra::Debug => &[ValType::I32, ValType::I32, ValType::I64],
        }
    }

    fn results(self) -> &'static [ValType] {
        match self {
            Extra::MakeCaseClosure
            | Extra::Running
            | Extra::MakeCoroutine
            | Extra::MakeTaggedCoroutine
            | Extra::CopyResumption
            | Extra::OwnResumption
            | Extra::ErrorIrritants
            | Extra::Debug
            | Extra::ErrorWho
            | Extra::ErrorTraceback
            | Extra::CaughtTrace => &[ValType::I64],
            Extra::ClosureSet | Extra::RootWindow | Extra::SetWinders | Extra::RaiseSite | Extra::AddSites => &[ValType::I32],
        }
    }

    /// The function index of the import.
    fn index(self) -> u32 {
        Convention::IMPORTED_FUNCTIONS + self as u32
    }
}

/// A module of compiled code and what a host needs to load it. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
#[derive(Clone, Debug, PartialEq)]
pub struct Compiled<'gc> {
    /// The module's bytes.
    pub bytes: Vec<u8>,
    /// The constants that the program vector holds from item `PROGRAM_CONSTANTS`, in order.
    pub constants: Vec<Value<'gc>>,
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
    /// For functions that were made from bytecode.
    pub handovers: Vec<Handover<'gc>>,
}

/// How a bytecode frame that waits for a call becomes the record of the same call. See [`crate::lite::Handovers`].
#[derive(Clone, Debug, PartialEq)]
pub struct Handover<'gc> {
    /// The function of the program.
    pub function: u32,
    /// The operation after the call.
    pub next: u32,
    /// The table slot of the call's resume function, counted from that of the form's body.
    pub resume: u32,
    /// Where the frame has the values that the record holds, in order.
    pub values: Vec<Origin<'gc>>,
}

/// Where a waiting bytecode frame has a value.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Origin<'gc> {
    /// It is the closure of the frame.
    This,
    Register(u32),
    Upvalue(u32),
    Constant(Value<'gc>),
}

impl<'gc> Handover<'gc> {
    /// Returns those of the calls in [`l5::Function::waits`] of `function`, which is number `index`. `resumes` has the table slot of each resume function, and `body` is that of the
    /// form's body. A call that needs a value which the frame does not have is left out.
    fn of(mc: &Mutation<'gc>, function: &l5::Function<'_, 'gc>, flow: &Flow, resumes: &HashMap<u32, u32>, index: usize, body: u32) -> Result<Vec<Self>, CompileError> {
        let mut handovers = Vec::new();
        if function.waits.is_empty() {
            return Ok(handovers);
        }
        let mut made = HashMap::from([(function.this, Origin::This)]);
        for block in function.blocks.iter() {
            mc.spend_work(block.insts.len() as u64)?;
            for inst in block.insts.iter() {
                match inst {
                    Inst::Const(dst, value) => _ = made.insert(*dst, Origin::Constant(*value)),
                    Inst::Upvalue(dst, index) => _ = made.insert(*dst, Origin::Upvalue(*index)),
                    _ => {}
                }
            }
        }
        let waits: HashMap<l5::Val, &l5::Wait> = function.waits.iter().map(|wait| (wait.result, wait)).collect();
        for node in &flow.nodes {
            let Stop::Call { inst, next } = node.stop else { continue };
            let (Some(&resume), Some(call)) = (resumes.get(&next), function.blocks[node.block as usize].insts.get(inst)) else { continue };
            let Some(wait) = call.defs().first().and_then(|result| waits.get(result)) else { continue };
            let live = &flow.live_in[next as usize];
            mc.spend_work((wait.registers.len() + live.len()) as u64)?;
            let registers: HashMap<l5::Val, u32> = wait.registers.iter().copied().collect();
            let mut values = Vec::with_capacity(live.len());
            for value in live {
                values.extend(registers.get(value).map(|&register| Origin::Register(register)).or_else(|| made.get(value).copied()));
            }
            if values.len() == live.len() {
                handovers.push(Handover { function: index as u32, next: wait.next, resume: resume - body, values });
            }
        }
        Ok(handovers)
    }
}

/// Returns whether `bits` refers to an object.
pub(crate) fn is_object(bits: u64) -> bool {
    bits & TAG_MASK == OBJECT_TAG
}

/// The constants of a compile, each listed once. Compiled code runs in the arena that compiled it, so a constant is the value
/// that the code quotes, whatever it is. Each one costs compile work.
#[derive(Default)]
struct Constants<'gc> {
    values: Vec<Value<'gc>>,
    index_of: HashMap<u64, u32>,
    /// The site entry of each place that the form describes, by function index and site number. See
    /// [`Constants::site_entry`].
    sites: HashMap<(usize, u32), Value<'gc>>,
    /// The site entries made so far, by the bits of their items, so places that describe the same levels share one entry.
    entries: HashMap<Vec<u64>, Value<'gc>>,
}

impl<'gc> Constants<'gc> {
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

    /// Returns the position of the object `value` in the list, adding it at its first use.
    fn index(&mut self, mc: &Mutation<'gc>, value: Value<'gc>) -> Result<u32, CompileError> {
        if let Some(&position) = self.index_of.get(&value.to_bits()) {
            return Ok(position);
        }
        mc.spend_work(CONSTANT_WORK)?;
        self.add(value)
    }

    /// Adds `value`, which is not in the list yet, and returns its position.
    fn add(&mut self, value: Value<'gc>) -> Result<u32, CompileError> {
        let position = u32::try_from(self.values.len()).map_err(|_| CompileError::TooManyConstants)?;
        self.values.push(value);
        self.index_of.insert(value.to_bits(), position);
        Ok(position)
    }

    /// Adds a `case-lambda` clause table constant and returns its position in [`Compiled::constants`].
    fn add_clauses(&mut self, mc: &Mutation<'gc>, entries: &[(u32, u32)]) -> Result<u32, CompileError> {
        mc.spend_work(CONSTANT_WORK + (entries.len() as u64).saturating_mul(ITEM_WORK))?;
        let clauses = WasmClauses::new(mc, entries.len(), 0).map_err(|_| CompileError::OutOfMemory)?;
        let items = clauses.items(mc);
        for (i, &(rel, arity)) in entries.iter().enumerate() {
            items.set(mc, i, u64::from(rel) | (u64::from(arity) << 32));
        }
        self.add(Value::object(mc, clauses))
    }
}

/// Returns item `index` of the program value `vector`, or `#f` past its end.
fn program_item<'gc>(mc: &Mutation<'gc>, vector: AnyVector<'gc>, index: usize) -> Value<'gc> {
    vector.get(mc, index).unwrap_or(Value::FALSE)
}

/// The units of compile work that each level of a site entry costs.
const LEVEL_WORK: u64 = 16;

/// Returns the items of the site entry of site `site` in `function`: the procedures inlined there, innermost first, then
/// `function` itself, each as its name, source, offset and arity. See `ragwort_wasm_gc::coroutines::records::debug` and `docs/wasm-abi/compiled-programs-and-loading.md`,
/// section 4.21. The positions follow the bytecode back end's old tables, so tracebacks match.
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
    /// The module's variables that hold closures of functions with no native variant. A call of one skips the search for a variant. It is only a hint:
    /// a variable may be assigned again.
    framed: HashSet<u32>,
    /// The index of the module's first own function, from which [`known::Code`] counts.
    own_base: u32,
    /// The table slot of the native variant of each function that has one and that a closure can have, from the table base.
    native_slots: Vec<Option<u32>>,
    /// The Wasm function index of the module's raise helper ([`raise_function`]), which raise sites outside a guard
    /// tail-call.
    raise: u32,
    /// The module's helpers. An emitter asks for one when it writes a call of it.
    helpers: RefCell<Helpers>,
    /// The module's imports of intrinsics. An emitter asks for one when it writes a call of it.
    intrinsics: RefCell<Imported>,
}

/// A function of a module that does seldom-run work out of line for the code of its forms. Its parameters are `i64`s, and so is its
/// result.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Helper {
    /// Part of a fast path.
    Path(ragwort_wasm_inline::Helper),
    /// Pauses with `.0` live values. See [`Convention::pause_helper`].
    Pause(usize),
    /// Calls a procedure with `.0` arguments. See [`Convention::call_helper`].
    Call(usize),
    /// Makes the call that a host call asked for. See [`Convention::host_call_helper`].
    HostCall,
    /// Raises into the top record what a native variant raised. See [`native_raise_function`].
    RaiseFromNative,
    /// Raises in the body of a guard whose handler reads `.0` values. See [`guarded_raise_function`].
    Raise(usize),
    /// Returns the flonum for the bits of a double, or `BROKEN` if its word cannot hold it.
    PackFlonum,
    /// Returns the bits of the double in any flonum.
    UnpackFlonum,
}

impl Helper {
    /// Makes the calls of import `import` that keep `kept` values.
    fn kept(import: Import, kept: usize) -> Helper {
        Helper::Path(ragwort_wasm_inline::Helper::Kept(import, kept))
    }

    /// The number of values that a site passes.
    fn values(self) -> usize {
        match self {
            Helper::Path(path) => path.values(),
            Helper::Pause(live) => live,
            Helper::Call(arguments) => arguments + 1,
            Helper::HostCall => 1,
            Helper::RaiseFromNative => 2,
            Helper::Raise(live) => live,
            Helper::PackFlonum | Helper::UnpackFlonum => 1,
        }
    }

    /// The number of parameters.
    fn params(self) -> usize {
        match self {
            Helper::Path(path) => path.params(),
            Helper::Pause(live) => live + 1,
            Helper::Call(arguments) => arguments + 1,
            Helper::HostCall => 1,
            Helper::RaiseFromNative => 2,
            Helper::Raise(live) => live + 4,
            Helper::PackFlonum | Helper::UnpackFlonum => 1,
        }
    }

    /// Returns the helper's function.
    fn function(self, convention: Convention) -> Function {
        match self {
            Helper::Path(path) => convention.paths.helper(path),
            Helper::Pause(live) => convention.pause_helper(live as u32),
            Helper::Call(arguments) => convention.call_helper(arguments as u32),
            Helper::HostCall => convention.host_call_helper(),
            Helper::Raise(live) => guarded_raise_function(convention, live as u32),
            Helper::RaiseFromNative => native_raise_function(convention),
            Helper::PackFlonum => convention.paths.pack_function(),
            Helper::UnpackFlonum => convention.paths.unpack_function(),
        }
    }
}

/// The helpers of a module, which its forms share.
#[derive(Clone, Default)]
struct Helpers {
    /// The Wasm function index of each.
    functions: BTreeMap<Helper, u32>,
    /// Those that the form being compiled adds, in the order of their function indices.
    added: Vec<Helper>,
    /// The function index of the next one that is added.
    next: u32,
}

impl Helpers {
    /// Returns the function of `helper`, adding it to the module at its first use. Returns `None` for one that takes more than
    /// [`MAX_SHARED_VALUES`].
    fn function(&mut self, helper: Helper) -> Option<u32> {
        if helper.values() > MAX_SHARED_VALUES {
            return None;
        }
        if let Some(&function) = self.functions.get(&helper) {
            return Some(function);
        }
        let function = self.next;
        self.next += 1;
        self.functions.insert(helper, function);
        self.added.push(helper);
        Some(function)
    }
}

/// The function indices that a module keeps for the intrinsics that it imports. Most modules call fewer than 20 of them. Each index
/// that no import takes costs an empty function, which the engine compiles.
const INTRINSIC_ROOM: usize = 96;

/// The intrinsics that a module imports, in the order of their first calls. Forms are added one at a time, so the module's own
/// functions come after `room` function indices that are kept for these imports. [`Builder::finish`] fills those that no import
/// took.
#[derive(Clone, Default)]
struct Imported {
    /// The function index of the first one.
    first: u32,
    /// [`INTRINSIC_ROOM`], or as many as the first form needs if that is more.
    room: usize,
    used: Vec<Intrinsic>,
    /// The function index of each of `used`.
    functions: HashMap<Intrinsic, u32>,
}

impl Imported {
    /// Returns the function of `intrinsic`, importing it at its first use.
    fn function(&mut self, intrinsic: Intrinsic) -> u32 {
        if let Some(&function) = self.functions.get(&intrinsic) {
            return function;
        }
        let function = self.first + self.used.len() as u32;
        self.used.push(intrinsic);
        self.functions.insert(intrinsic, function);
        function
    }

    /// Returns whether `needs` and the intrinsics imported so far fit in the kept indices.
    fn has_room(&self, needs: &Needs) -> bool {
        let mut wanted = self.used.len();
        for intrinsic in &needs.0 {
            if !self.functions.contains_key(intrinsic) {
                wanted += 1;
            }
        }
        wanted <= self.room
    }
}

/// The intrinsics that the code of a form may call.
struct Needs(HashSet<Intrinsic>);

impl Needs {
    /// Finds the needs of `program`, charging compile work for each instruction.
    fn of(mc: &Mutation<'_>, program: &l5::Program<'_, '_>) -> Result<Needs, CompileError> {
        // A list that a call spreads is tested with `list?`, and a switch compares its keys with `eqv?` or `equal?`.
        let mut needs = HashSet::from([Intrinsic::IsList, Intrinsic::Eqv, Intrinsic::Equal]);
        for function in program.functions.iter() {
            for block in function.blocks.iter() {
                mc.spend_work(block.insts.len() as u64 + 1)?;
                for inst in block.insts.iter() {
                    if let l5::Inst::Prim { prim: Prim::Intrinsic(intrinsic), .. } = inst {
                        needs.insert(*intrinsic);
                    }
                }
            }
        }
        Ok(Needs(needs))
    }
}

/// The host functions that a module can declare typed imports for.
struct HostImports {
    hosts: &'static [&'static [ragwort_common_core::host::HostDef]],
    /// Whether only the host functions that the form calls are imported, as in a module of one form.
    only_used: bool,
}

/// Compiles `program` to a module.
#[cfg(test)]
pub fn compile<'gc>(mc: &Mutation<'gc>, program: &l5::Program<'_, 'gc>) -> Result<Compiled<'gc>, CompileError> {
    compile_with_hosts(mc, program, &ir::Origins::default(), &[])
}

/// Compiles `program` to a module of its own, with the host functions `hosts` that it may call.
fn compile_with_hosts<'gc>(
    mc: &Mutation<'gc>,
    program: &l5::Program<'_, 'gc>,
    origins: &ir::Origins<'gc>,
    hosts: &'static [&'static [ragwort_common_core::host::HostDef]],
) -> Result<Compiled<'gc>, CompileError> {
    let mut builder = Builder::new();
    let (form, constants, handovers) = builder.add_with_hosts(mc, program, &Needs::of(mc, program)?, origins, "init", HostImports { hosts, only_used: true }, HashSet::new())?;
    let linked = builder.finish();
    Ok(Compiled { bytes: linked.bytes, constants, table_size: linked.table_size, root: form.root, slots: form.slots, cells: form.cells, init: None, handovers })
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

/// The function index of a module's first typed host import. Its imports of intrinsics follow those, and its own functions follow
/// the [`Intrinsic::COUNT`] indices kept for them.
const FIRST_TYPED_HOST: u32 = HOST_CALL_IMPORT + 1;

/// The type of the export of an intrinsic, `(i32) -> i64`, which `gc_table_set_hinted` has too.
const INTRINSIC_TYPE: u32 = Import::TableSetHinted as u32;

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

/// Adds `program` to `open` as its next form, whose bytes [`OpenModule::next_cell`] gave a cell.
fn next_form<'gc>(
    mc: &Mutation<'gc>,
    program: &l5::Program<'_, 'gc>,
    names: &ir::Origins<'gc>,
    hosts: &'static [&'static [ragwort_common_core::host::HostDef]],
    fixed: HashSet<u32>,
    open: &mut OpenModule,
) -> Result<Compiled<'gc>, CompileError> {
    let builder = &mut open.builder;
    let number = u32::try_from(builder.len()).map_err(|_| CompileError::TooLarge)?;
    let init = format!("init{number}");
    let (form, constants, handovers) = builder.add_with_hosts(mc, program, &Needs::of(mc, program)?, names, &init, HostImports { hosts, only_used: false }, fixed)?;
    Ok(Compiled {
        bytes: Vec::new(),
        constants,
        table_size: form.table_size,
        root: form.root,
        slots: form.slots,
        cells: form.cells,
        init: Some(number),
        handovers,
    })
}

impl OpenModule {
    /// Returns the code cell for the form `program`, which goes into this module next. Finishes the module first if it has no room for the form's
    /// imports.
    fn next_cell<'gc>(&mut self, mc: &Mutation<'gc>, program: &l5::Program<'_, 'gc>) -> Result<Value<'gc>, CompileError> {
        if !self.builder.has_room(&Needs::of(mc, program)?) {
            self.finish(mc)?;
        }
        self.cell(mc)
    }
}

/// Returns the module variables that `program` reads or writes and that no code assigns after their definition.
fn fixed_slots<'gc>(mc: &Mutation<'gc>, program: &l5::Program<'_, 'gc>, unit: Option<&module::Unit<'_, 'gc>>) -> Result<HashSet<u32>, CompileError> {
    let mut fixed = HashSet::new();
    let Some(unit) = unit else { return Ok(fixed) };
    for block in program.functions.iter().flat_map(|function| function.blocks.iter()) {
        mc.spend_work(block.insts.len() as u64 + 1)?;
        for inst in block.insts.iter() {
            if let l5::Inst::Prim { prim: Prim::Slot(_, slot), .. } = inst
                && unit.is_fixed(*slot)
            {
                fixed.insert(*slot);
            }
        }
    }
    Ok(fixed)
}

/// Adds `program` to `open` as its next form, and returns the form's program value and its handovers.
pub(crate) fn add_form<'gc>(
    mc: &Mutation<'gc>,
    program: &l5::Program<'_, 'gc>,
    names: &ir::Origins<'gc>,
    hosts: &'static [&'static [ragwort_common_core::host::HostDef]],
    open: &mut OpenModule,
) -> Result<(Value<'gc>, Vec<Handover<'gc>>), CompileError> {
    let cell = open.next_cell(mc, program)?;
    let mut form = next_form(mc, program, names, hosts, HashSet::new(), open)?;
    let handovers = std::mem::take(&mut form.handovers);
    Ok((form.to_shared_value(mc, cell)?, handovers))
}

/// Whether every form is compiled through its bytecode, to test and measure that way.
const THROUGH_BYTECODE: bool = option_env!("RAGWORT_THROUGH_BYTECODE").is_some();

/// Compiles `form` through the passes of `pipeline` and the code generator. Its thunk is the program value of the module ([`Compiled::to_value`]); it stores no
/// procedures, and its templates are those of the shared passes.
///
/// With `into`, the form goes into that module as its next form, and the program value holds the module's code cell in place
/// of bytes. The value's `root` counts from that module's table base. If the module has no room for the form's imports, it is
/// finished first, and the form starts the next one.
pub fn compile_form<'id, 'gc>(
    mc: &Mutation<'gc>,
    pipeline: Pipeline<'_>,
    form: Lowered<'id, 'gc>,
    names: &mut ir::Origins<'gc>,
    unit: Option<&module::Unit<'_, 'gc>>,
    into: Option<&mut OpenModule>,
) -> Result<crate::front::Compiled<'gc>, CompileError> {
    let trees = ragwort_common_alloc::Arena::new();
    let hosts = unit.map(module::Unit::hosts).unwrap_or(&[]);
    let (mut program, snapshots) = if THROUGH_BYTECODE {
        let (emitted, snapshots) = pipeline.lower(mc, crate::lite::ToLite, form, names, unit)?;
        let mut sources = Vec::with_capacity(emitted.functions.len());
        for function in &emitted.functions {
            sources.push(function.source());
        }
        let (program, _) = crate::lite::Lift::new(&trees, mc, &sources, hosts).program()?;
        #[cfg(debug_assertions)]
        program.check();
        (program, snapshots)
    } else {
        pipeline.lower_to_l5(mc, &trees, form, names, unit)?
    };
    Pipeline::admit_bytes(mc, trees.used(), trees.used())?;
    pipeline.optimize_l5(&mut program);
    program.unbox(mc, &trees)?;
    program.pack(mc, &trees)?;
    let mut cell = None;
    let mut compiled = if let Some(module) = into {
        cell = Some(module.next_cell(mc, &program)?);
        next_form(mc, &program, names, hosts, fixed_slots(mc, &program, unit)?, module)?
    } else {
        compile_with_hosts(mc, &program, names, hosts)?
    };
    // A template's constants go after the form's, so the template finds them in its procedure's program vector
    // ([`RuntimeAccess::program_of`](crate::RuntimeAccess::program_of)).
    let mut templates = Vec::with_capacity(snapshots.len());
    for snapshot in snapshots {
        let mut inline = snapshot.inline;
        if !snapshot.constants.is_empty() {
            let mut pool = Vec::with_capacity(snapshot.constants.len());
            for constant in snapshot.constants {
                // Constant `i` of the form is item `PROGRAM_CONSTANTS + i` of its program vector.
                let item = compiled.constants.len().checked_add(ragwort_wasm_layout::PROGRAM_CONSTANTS as usize).ok_or(CompileError::TooLarge)?;
                pool.push(u32::try_from(item).map_err(|_| CompileError::TooLarge)?);
                compiled.constants.push(constant);
            }
            inline.pool = pool.into();
        }
        templates.push(Made { slot: snapshot.slot, inline, whole: snapshot.whole });
    }
    let thunk = match cell {
        Some(cell) => compiled.to_shared_value(mc, cell)?,
        None => compiled.to_value(mc)?,
    };
    Ok(crate::front::Compiled { thunk, templates })
}

impl<'gc> Compiled<'gc> {
    /// Returns the **program value** of the module, which holds it in the arena that compiled it: an immutable vector of a
    /// mark, the module's bytes as a bytevector, an immutable vector of the constants' values in order, `table_size`,
    /// `root`, `slots`, `cells` and `init` (`-1` for `None`). The arena charges the value's memory.
    pub fn to_value(&self, mc: &Mutation<'gc>) -> Result<Value<'gc>, CompileError> {
        let bytes = Bytevectors::new(mc).from_slice(&self.bytes).map_err(|_| CompileError::OutOfMemory)?;
        self.program_value(mc, bytes.value(mc))
    }

    /// Returns the program value of a form of a module that several forms share, as [`Compiled::to_value`] does, but with the
    /// code cell `cell` ([`code_cell`]) where the bytes go. Every form of the module holds the same cell.
    pub fn to_shared_value(&self, mc: &Mutation<'gc>, cell: Value<'gc>) -> Result<Value<'gc>, CompileError> {
        self.program_value(mc, cell)
    }

    /// Makes the program value whose item for the code is `code`.
    fn program_value(&self, mc: &Mutation<'gc>, code: Value<'gc>) -> Result<Value<'gc>, CompileError> {
        let vectors = Vectors::new(mc);
        let constants = vectors.immutable_from_slice(&self.constants).map_err(|_| CompileError::OutOfMemory)?;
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
}

/// The parts of a program value that `Compiled::to_value` made, as they are in the arena: the module's bytes and the
/// constants' values, which the loader puts into the program vector as they are.
#[derive(Clone, Copy)]
pub struct ProgramValue<'gc> {
    pub code: ProgramCode<'gc>,
    pub values: AnyVector<'gc>,
    pub table_size: u32,
    pub root: u32,
    pub slots: u32,
    pub cells: u32,
    /// As `Compiled::init`.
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

/// Fails with [`CompileError::InvalidIrFound`] if `function` uses an operation where it cannot stand.
fn check(function: &l5::Function<'_, '_>) -> Result<(), CompileError> {
    for block in function.blocks.iter() {
        for inst in block.insts.iter() {
            match inst {
                Inst::Const(..)
                | Inst::ConstI64(..)
                | Inst::ConstF64(..)
                | Inst::UnboxI64 { .. }
                | Inst::BoxI64 { .. }
                | Inst::UnboxF64 { .. }
                | Inst::BoxF64 { .. }
                | Inst::BoxBool { .. }
                | Inst::Unboxed { .. }
                | Inst::TestFlonum { .. }
                | Inst::Upvalue(..)
                | Inst::Closures { .. }
                | Inst::Call { .. }
                | Inst::Take { .. }
                | Inst::Caught { .. }
                | Inst::Pin { .. }
                | Inst::Store { .. }
                | Inst::Item { .. } => {}
                Inst::Prim { prim, spread, .. } => check_prim(prim, *spread, false)?,
            }
        }
        match &block.end {
            End::Jump(..)
            | End::Branch { .. }
            | End::Return(_)
            | End::ReturnAll(_)
            | End::ReturnValues { .. }
            | End::Switch { .. }
            | End::TailCall { .. }
            | End::Guard { .. } => {}
            End::TailPrim { prim, spread, .. } => check_prim(prim, *spread, true)?,
        }
    }
    Ok(())
}

/// Fails with [`CompileError::InvalidIrFound`] if `prim` cannot stand where it is used.
fn check_prim(prim: &Prim, spread: bool, tail: bool) -> Result<(), CompileError> {
    match prim {
        Prim::Values => {
            if tail {
                Err(CompileError::InvalidIrFound("`values` as a primitive in tail position"))
            } else {
                Ok(())
            }
        }
        Prim::Taken => Err(CompileError::InvalidIrFound("a read of taken values")),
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
        Prim::Request(Request::Resume | Request::ResumeList | Request::Yield) => Ok(()),
        Prim::Request(
            Request::Apply
            | Request::Raise
            | Request::RaiseAgain
            | Request::WithMark
            | Request::CallCc
            | Request::CallEc
            | Request::Receive
            | Request::Collect
            | Request::YieldTo
            | Request::ResumeError
            | Request::Close
            | Request::Reset
            | Request::Finally
            | Request::DebugInfo
            | Request::DebugTraceback,
        ) => {
            if spread {
                // The expander rejects these in `rg/intr/apply`, and no pass makes a spread call of one.
                Err(CompileError::InvalidIrFound("a spread request that cannot be spread"))
            } else {
                Ok(())
            }
        }
        // L5 lowers `take-values` to `Inst::Take`, so it never reaches here as a primitive.
        Prim::Request(Request::Take) => Err(CompileError::InvalidIrFound("a take-values request primitive")),
        Prim::Host { .. } => Ok(()),
    }
}

/// The module's `init(root)`: returns 0 if the runtime's layout stamp differs from the module's, else stores the
/// runtime's addresses and the byte offset of root slot `root`, which holds the program vector, asks for the module's
/// `cells` inline table-read cells, registers the form's sites vector and its guards, and returns 1. Returns 2 if the runtime
/// had no memory for the cells or the form.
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
    let (len, item) = sites;
    convention.table_index(&mut code, plan.table);
    code.i32_const(len as i32).local_get(0).i32_const(item as i32);
    if cells > 0 {
        code.global_get(plan.cells);
    } else {
        code.i32_const(0);
    }
    code.call(Extra::AddSites.index()).i32_const(0).i32_lt_s().if_(wasm_encoder::BlockType::Empty).i32_const(2).return_().end();
    for &(resume_slot, catch_slot, winders_slot) in guards {
        convention.table_index(&mut code, resume_slot);
        convention.table_index(&mut code, catch_slot);
        code.i32_const(winders_slot as i32);
        convention.call_runtime(&mut code, crate::wasm::Control::AddGuard);
        code.drop();
    }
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
    shared_raise(convention, None)
}

/// Returns the helper that raise sites in the body of a guard tail-call. Its parameters are the `live` values that the guard's catch
/// function reads, those of [`raise_function`], and the catch function as an index from the module's table base. It writes the
/// guard's record, so that the raise lands in the guard.
fn guarded_raise_function(convention: Convention, live: u32) -> Function {
    shared_raise(convention, Some(live))
}

/// Returns the helper that raises into the top record what a native variant raised. Its parameters are the raised value and the status that the variant left:
/// `NATIVE_RAISE` for a raise of the value, else that of a fault.
fn native_raise_function(convention: Convention) -> Function {
    let convention = convention.with_scratch(2);
    let mut function = Function::new(Scratch::LOCALS);
    let mut code = function.instructions();
    code.local_get(1).i64_const(i64::from(crate::wasm::NATIVE_RAISE)).i64_eq().if_(BlockType::Empty);
    code.local_get(0);
    convention.control_call(&mut code, crate::wasm::Control::Raise);
    code.end();
    code.local_get(1).i32_wrap_i64();
    convention.control_call(&mut code, crate::wasm::Control::RaiseFault);
    code.unreachable().end();
    function
}

/// Returns the entry of a function whose code is in its native variant `native`, with `params` parameters: it calls the variant and returns its value into the
/// top record, or raises there. It charges no work, since the variant does.
fn native_entry(convention: Convention, params: u32, native: u32, raise: u32) -> Function {
    let convention = convention.with_scratch(params);
    let result = convention.scratch.value;
    let mut function = Function::new(Scratch::LOCALS);
    let mut code = function.instructions();
    for param in 0..params {
        code.local_get(param);
    }
    code.call(native).local_tee(result);
    code.i64_const(ragwort_wasm_layout::ERROR_SENTINEL as i64).i64_eq().if_(BlockType::Empty);
    let value = MemArg { offset: u64::from(ragwort_wasm_layout::WINDOW_VALUE), align: 3, target: MemArgTarget::Memory(convention.paths.memory), ordering: None };
    code.global_get(convention.paths.window).i64_load(value);
    convention.paths.last_error(&mut code);
    code.i64_extend_i32_s().return_call(raise);
    code.end();
    convention.return_value(&mut code, result);
    code.unreachable().end();
    function
}

fn shared_raise(convention: Convention, live: Option<u32>) -> Function {
    // The parameters, then an `i32` for the status, then the scratch locals.
    let program = live.unwrap_or(0);
    let (item, given, catch) = (program + 1, program + 2, program + 3);
    let status = if live.is_some() {
        catch + 1
    } else {
        catch
    };
    let convention = convention.with_scratch(status + 1);
    let mut function = Function::new([(1, ValType::I32), Scratch::LOCALS[0], Scratch::LOCALS[1]]);
    let mut code = function.instructions();
    // The status is read first: every export call, `gcc_raise_site` too, clears the last-error word.
    code.local_get(given).i64_const(READ_LAST_ERROR).i64_eq().if_(BlockType::Result(ValType::I32));
    convention.paths.last_error(&mut code);
    code.else_().local_get(given).i32_wrap_i64().end().local_set(status);
    code.local_get(item).i64_const(0).i64_ge_s().if_(BlockType::Empty);
    code.local_get(program).local_get(item).i32_wrap_i64().call(Extra::RaiseSite.index()).drop();
    code.end();
    if let Some(live) = live {
        let values: Vec<u32> = (0..live).collect();
        convention.push_record(&mut code, crate::wasm::Record { resume: crate::wasm::ResumeIndex::Local(catch), ..crate::wasm::Record::call(0) }, &values);
    }
    code.local_get(status);
    convention.control_call(&mut code, crate::wasm::Control::RaiseFault);
    code.unreachable().end();
    function
}

/// Emits a raise of `fault` from a resume function, restoring `record` as `Window.frame` first if the continuation node
/// is inside a guard so `gcc_raise_fault` lands in that guard instead of skipping it.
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
        Resume::Pause | Resume::Caught | Resume::Cut => {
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
        Resume::ReturnAll => {
            let convention = convention.with_scratch(2);
            let mut locals = Scratch::LOCALS.to_vec();
            locals.push((1, ValType::I64));
            let mut wasm = Function::new(locals);
            let mut code = wasm.instructions();
            // Without the work to move the values, the block's end gets them as a list, which is paid for as any other list is.
            code.block(BlockType::Empty);
            convention.pay_for_values(&mut code, 1, 0);
            convention.lower_sp_below(&mut code, 0, 1);
            convention.return_value(&mut code, 1);
            code.end();
            collected(convention, plan, flow, index, node, &mut code, 2 + Scratch::COUNT);
            code.end();
            wasm
        }
        Resume::PassOn { leading } => {
            let convention = convention.with_scratch(2);
            let first = 2 + Scratch::COUNT;
            let mut locals = Scratch::LOCALS.to_vec();
            locals.push((leading as u32 + 1, ValType::I64));
            let mut wasm = Function::new(locals);
            let mut code = wasm.instructions();
            let l5::End::ReturnValues { args, .. } = &function.blocks[flow.nodes[node as usize].block as usize].end else {
                unreachable!("such a node ends in a return of values")
            };
            // Without the work to move the values, the block's end gets them as a list, which is paid for as any other list is.
            code.block(BlockType::Empty);
            convention.pay_for_values(&mut code, 1, 0);
            let mut own = Vec::with_capacity(leading);
            for (local, value) in (first..).zip(&args[..leading]) {
                let slot = flow.live_in[node as usize].iter().position(|live| live == value).expect("a value that the end reads is live");
                convention.record_value(&mut code, 0, RECORD_HEADER_SLOTS + slot as u32);
                code.local_set(local);
                own.push(local);
            }
            convention.pass_on(&mut code, 0, &own, 1);
            code.end();
            collected(convention, plan, flow, index, node, &mut code, first + leading as u32);
            code.end();
            wasm
        }
        Resume::Collect => {
            let convention = convention.with_scratch(2);
            let list_local = 2 + Scratch::COUNT;
            let mut locals = Scratch::LOCALS.to_vec();
            locals.push((1, ValType::I64));
            let mut wasm = Function::new(locals);
            let mut code = wasm.instructions();
            collected(convention, plan, flow, index, node, &mut code, list_local);
            code.end();
            wasm
        }
        Resume::Take { count } => {
            let convention = convention.with_scratch(2);
            let mut wasm = Function::new(Scratch::LOCALS);
            let mut code = wasm.instructions();
            convention.is_values(&mut code, 1);
            if count == 1 {
                code.if_(BlockType::Empty);
                resume_raise(convention, &mut code, guarded, Fault::Arity);
                code.end();
                code.local_get(1);
            } else {
                code.if_(BlockType::Result(ValType::I32));
                convention.value_count(&mut code);
                code.i64_const(count as i64).i64_ne().else_().i32_const(1).end();
                code.if_(BlockType::Empty);
                resume_raise(convention, &mut code, guarded, Fault::Arity);
                code.end();
                // The values are the top slots, so each is at a fixed distance below `sp`.
                let first = convention.scratch.address;
                let word = MemArg { offset: u64::from(WINDOW_SP), align: 2, target: MemArgTarget::Memory(convention.paths.memory), ordering: None };
                code.global_get(convention.paths.window).i32_load(word).i32_const(8 * count as i32).i32_sub().local_set(first);
                for position in 0..count as u64 {
                    code.local_get(first).i64_load(MemArg { offset: 8 * position, align: 3, ..word });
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

/// Ends a resume function: makes a list of the returned values, in the `i64` local `list`, and goes on at head `node` with it.
fn collected(convention: Convention, plan: &Plan, flow: &Flow, index: usize, node: u32, code: &mut wasm_encoder::InstructionSink<'_>, list: u32) {
    code.local_get(1);
    convention.call_runtime(code, crate::wasm::Control::ValuesList);
    code.local_set(list);
    convention.raise_on_error(code, list);
    code.local_get(list);
    for slot in 0..flow.live_in[node as usize].len() as u32 {
        convention.record_value(code, 0, RECORD_HEADER_SLOTS + slot);
    }
    convention.lower_sp(code, 0);
    code.return_call(plan.regions[index][&node]);
}

/// A guard catch shim `(record: i32, raised: i64) -> i64`: reloads `handler_live` from their positions in `saved_live`, which every record
/// that is written in the guard's body starts with,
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

/// Shared continuation shim for `Request::Receive`: calls the consumer in slot `RECORD_HEADER_SLOTS` with what the producer returned,
/// and drops the record. See [`Convention::call_with_values`].
fn receive_resume_function(convention: Convention) -> Function {
    let convention = convention.with_scratch(2);
    let consumer = 2 + Scratch::COUNT;
    let mut locals = Scratch::LOCALS.to_vec();
    locals.push((1, ValType::I64));
    let mut wasm = Function::new(locals);
    let mut code = wasm.instructions();
    convention.record_value(&mut code, 0, RECORD_HEADER_SLOTS);
    code.local_set(consumer);
    convention.call_with_values(&mut code, consumer, 1, RECORD_HEADER_SLOTS + 1);
    code.unreachable().end();
    wasm
}

/// Shared continuation shim for tail `Request::Collect`: converts the producer's return value(s) to a list via
/// `gcc_values_list`, lowers `sp`, and returns that list to the caller's record.
fn collect_tail_resume_function(convention: Convention) -> Function {
    let convention = convention.with_scratch(2);
    let list = 2 + Scratch::COUNT;
    let mut locals = Scratch::LOCALS.to_vec();
    locals.push((1, ValType::I64));
    let mut wasm = Function::new(locals);
    let mut code = wasm.instructions();
    code.local_get(1);
    convention.call_runtime(&mut code, crate::wasm::Control::ValuesList);
    code.local_set(list);
    convention.raise_on_error(&mut code, list);
    convention.lower_sp(&mut code, 0);
    convention.return_value(&mut code, list);
    code.end();
    wasm
}

/// Fails with [`CompileError::TooLarge`] if a function has more than [`MAX_FUNCTION_BYTES`] `bytes` of code.
fn check_function(bytes: usize) -> Result<(), CompileError> {
    if bytes > MAX_FUNCTION_BYTES {
        return Err(CompileError::TooLarge);
    }
    Ok(())
}
