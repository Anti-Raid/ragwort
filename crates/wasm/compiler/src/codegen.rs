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
use ragwort_common_compiler::{CompileError, Prim};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::layout::{OBJECT_TAG, TAG_MASK};
use ragwort_common_types::pair::Pair;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::vector::AnyVector;
use ragwort_wasm_layout::{ARITY_REST, PARAMS_MAX};
use wasm_encoder::{
    CodeSection, ConstExpr, ElementSection, Elements, EntityType, ExportKind, ExportSection, Function, FunctionSection, GlobalSection,
    GlobalType, ImportSection, Module, TypeSection, ValType,
};

use crate::{Convention, RUNTIME_MODULE, Scratch};

mod flow;
mod function;

use flow::Flow;

#[cfg(test)]
#[path = "tests/codegen.rs"]
mod tests;

/// The most parameters of a region function. A region whose head has more live values fails with
/// [`CompileError::TooLarge`].
const MAX_REGION_PARAMS: usize = 1000;

/// The most locals of one Wasm function, past which a compile fails with [`CompileError::TooLarge`].
const MAX_LOCALS: usize = 50_000;

/// A runtime export that compiled code calls, besides the fast paths' and the convention's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Extra {
    MakeClosure,
    ClosureSet,
    ClosureGet,
    RootWindow,
}

impl Extra {
    const ALL: [Extra; 4] = [Extra::MakeClosure, Extra::ClosureSet, Extra::ClosureGet, Extra::RootWindow];

    fn name(self) -> &'static str {
        match self {
            Extra::MakeClosure => "gc_make_closure",
            Extra::ClosureSet => "gc_closure_set",
            Extra::ClosureGet => "gc_closure_get",
            Extra::RootWindow => "gc_root_window",
        }
    }

    fn params(self) -> &'static [ValType] {
        match self {
            Extra::MakeClosure => &[ValType::I32, ValType::I32, ValType::I32],
            Extra::ClosureSet => &[ValType::I64, ValType::I32, ValType::I64],
            Extra::ClosureGet => &[ValType::I64, ValType::I32],
            Extra::RootWindow => &[],
        }
    }

    fn results(self) -> &'static [ValType] {
        match self {
            Extra::MakeClosure | Extra::ClosureGet => &[ValType::I64],
            Extra::ClosureSet | Extra::RootWindow => &[ValType::I32],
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
}

/// A constant that the loader makes in the runtime. Parts that are other constants come earlier in the list.
#[derive(Clone, Debug, PartialEq)]
pub enum Constant {
    String(String),
    /// An interned symbol of this name.
    Symbol(String),
    /// A flonum that does not fit in a value word.
    Flonum(f64),
    Pair(Part, Part),
    /// An immutable vector.
    Vector(Vec<Part>),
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

/// The constants of a compile, each made once.
struct Constants {
    list: Vec<Constant>,
    index_of: HashMap<u64, u32>,
}

impl Constants {
    fn new() -> Constants {
        Constants { list: Vec::new(), index_of: HashMap::new() }
    }

    /// Returns the position of the object `root` in the list, adding it and its parts first.
    fn index<'gc>(&mut self, mc: &Mutation<'gc>, root: Value<'gc>) -> Result<u32, CompileError> {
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
                self.index_of.insert(bits, position);
                open.remove(&bits);
                stack.pop();
                continue;
            }
            open.insert(bits);
            if let Some(top) = stack.last_mut() {
                top.1 = true;
            }
            for part in parts_of(mc, value) {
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

    fn part(&self, value: Value<'_>) -> Part {
        let bits = value.to_bits();
        if is_object(bits) {
            Part::Constant(self.index_of.get(&bits).copied().unwrap_or(0))
        } else {
            Part::Bits(bits)
        }
    }

    /// Returns the constant for `value`, whose parts are in the list already.
    fn constant<'gc>(&self, mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Constant, CompileError> {
        if value.is_flonum() {
            let double = value.as_flonum(mc).ok_or(CompileError::NotYet("a constant of this kind"))?;
            return Ok(Constant::Flonum(double));
        }
        if let Some(pair) = Pair::of(value) {
            return Ok(Constant::Pair(self.part(pair.head(mc)), self.part(pair.tail(mc))));
        }
        if let Some(vector) = AnyVector::of(value) {
            let mut items = Vec::with_capacity(vector.len(mc));
            for index in 0..vector.len(mc) {
                let item = vector.get(mc, index).ok_or(CompileError::NotYet("a constant of this kind"))?;
                items.push(self.part(item));
            }
            return Ok(Constant::Vector(items));
        }
        let strings = Strings::new(mc);
        if let Some(string) = strings.string(value) {
            return Ok(Constant::String(string::to_string(&strings, string)));
        }
        if let Some(symbol) = Symbol::of(value) {
            if !symbol.is_interned(mc) {
                return Err(CompileError::NotYet("an uninterned symbol constant"));
            }
            return Ok(Constant::Symbol(string::to_string(&strings, symbol.name(mc))));
        }
        Err(CompileError::NotYet("a constant of this kind"))
    }
}

/// Returns the values that the constant `value` holds.
fn parts_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Vec<Value<'gc>> {
    let mut parts = Vec::new();
    if let Some(pair) = Pair::of(value) {
        parts.push(pair.head(mc));
        parts.push(pair.tail(mc));
    } else if let Some(vector) = AnyVector::of(value) {
        for index in 0..vector.len(mc) {
            if let Some(item) = vector.get(mc, index) {
                parts.push(item);
            }
        }
    }
    parts
}

/// Where each function of the module goes.
struct Plan {
    /// For each L5 function, the Wasm function index of each head's region function, by block.
    regions: Vec<HashMap<u32, u32>>,
    /// For each L5 function, the table slot, from the table base, of each head's resume function, by block.
    resumes: Vec<HashMap<u32, u32>>,
    /// For each L5 function, the Wasm function index of each head's resume function, by block.
    resume_functions: Vec<HashMap<u32, u32>>,
    /// For each L5 function, the closure arity word: its parameter count, with `ARITY_REST` for a rest list.
    arities: Vec<u32>,
    /// The type index of a region function by its parameter count.
    region_types: HashMap<usize, u32>,
    /// The global that holds `gc_root_window()`.
    roots: u32,
    /// The global that holds the byte offset of the program's root slot.
    program: u32,
}

/// Compiles `program` to a module. Fails with [`CompileError::NotYet`] if it uses what this round cannot compile.
pub fn compile<'gc>(mc: &Mutation<'gc>, program: &l5::Program<'_, 'gc>) -> Result<Compiled, CompileError> {
    let mut flows = Vec::with_capacity(program.functions.len());
    for function in program.functions.iter() {
        check(function)?;
        flows.push(Flow::of(function)?);
    }

    let mut types = TypeSection::new();
    let mut imports = ImportSection::new();
    let mut globals = GlobalSection::new();
    let convention = Convention::declare(&mut types, &mut imports, &mut globals);
    for (position, extra) in (0..).zip(Extra::ALL) {
        types.ty().function(extra.params().iter().copied(), extra.results().iter().copied());
        imports.import(RUNTIME_MODULE, extra.name(), EntityType::Function(Convention::DECLARED_TYPES + position));
    }
    let init_type = Convention::DECLARED_TYPES + Extra::ALL.len() as u32;
    types.ty().function([ValType::I32], [ValType::I32]);
    let mut next_type = init_type + 1;
    let roots = Convention::DECLARED_GLOBALS;
    let program_global = roots + 1;
    globals.global(GlobalType { val_type: ValType::I32, mutable: true, shared: false }, &ConstExpr::i32_const(0));
    globals.global(GlobalType { val_type: ValType::I32, mutable: true, shared: false }, &ConstExpr::i32_const(0));

    let count = program.functions.len() as u32;
    let first_own = Convention::IMPORTED_FUNCTIONS + Extra::ALL.len() as u32;
    let mut plan = Plan {
        regions: Vec::new(),
        resumes: Vec::new(),
        resume_functions: Vec::new(),
        arities: Vec::new(),
        region_types: HashMap::new(),
        roots,
        program: program_global,
    };
    // The init function first, then every region function, then every resume function.
    let mut next_function = first_own + 1;
    for (function, flow) in program.functions.iter().zip(&flows) {
        let mut regions = HashMap::new();
        for &block in &flow.order {
            if !flow.is_head[block as usize] {
                continue;
            }
            regions.insert(block, next_function);
            next_function += 1;
            if block != 0 {
                let params = function.blocks[block as usize].params.len() + flow.live_in[block as usize].len();
                if params > MAX_REGION_PARAMS {
                    return Err(CompileError::TooLarge);
                }
                if let std::collections::hash_map::Entry::Vacant(entry) = plan.region_types.entry(params) {
                    types.ty().function(vec![ValType::I64; params], [ValType::I64]);
                    entry.insert(next_type);
                    next_type += 1;
                }
            }
        }
        plan.regions.push(regions);
        let mut arity = function.params.len() as u32;
        if function.rest.is_some() {
            arity |= ARITY_REST;
        }
        plan.arities.push(arity);
    }
    let mut next_slot = count;
    for flow in &flows {
        let mut resumes = HashMap::new();
        let mut resume_functions = HashMap::new();
        for &block in &flow.order {
            if flow.is_head[block as usize] {
                resumes.insert(block, next_slot);
                resume_functions.insert(block, next_function);
                next_slot += 1;
                next_function += 1;
            }
        }
        plan.resumes.push(resumes);
        plan.resume_functions.push(resume_functions);
    }

    let mut declared = FunctionSection::new();
    let mut code = CodeSection::new();
    let mut constants = Constants::new();
    let mut slots = 0;

    declared.function(init_type);
    code.function(&init_function(convention, &plan));

    for (index, (function, flow)) in program.functions.iter().zip(&flows).enumerate() {
        for &block in &flow.order {
            if !flow.is_head[block as usize] {
                continue;
            }
            let ty = if block == 0 {
                convention.types.calls[entry_params(function) - 1]
            } else {
                let params = function.blocks[block as usize].params.len() + flow.live_in[block as usize].len();
                plan.region_types[&params]
            };
            declared.function(ty);
            let mut emitter = function::Emitter::new(mc, convention, &plan, &mut constants, function, flow, index, block)?;
            code.function(&emitter.region()?);
            slots = slots.max(emitter.slots());
        }
    }
    let mut table = Vec::new();
    for regions in &plan.regions {
        table.push(regions[&0]);
    }
    for (index, (function, flow)) in program.functions.iter().zip(&flows).enumerate() {
        for &block in &flow.order {
            if !flow.is_head[block as usize] {
                continue;
            }
            declared.function(convention.types.resume);
            code.function(&resume_function(convention, &plan, function, flow, index, block));
            table.push(plan.resume_functions[index][&block]);
        }
    }

    let mut exports = ExportSection::new();
    exports.export("init", ExportKind::Func, first_own);
    let mut elements = ElementSection::new();
    elements.active(Some(convention.table), &ConstExpr::global_get(convention.table_base), Elements::Functions(table.into()));
    let mut module = Module::new();
    module.section(&types).section(&imports).section(&declared).section(&globals).section(&exports).section(&elements).section(&code);
    Ok(Compiled { bytes: module.finish(), constants: constants.list, table_size: next_slot, root: count - 1, slots })
}

/// Returns the Wasm parameters of a function's entry: the closure, then each parameter, then the rest list.
fn entry_params(function: &l5::Function<'_, '_>) -> usize {
    1 + function.params.len() + usize::from(function.rest.is_some())
}

/// Fails with [`CompileError::NotYet`] if `function` uses what this round cannot compile.
fn check(function: &l5::Function<'_, '_>) -> Result<(), CompileError> {
    if function.optional > 0 {
        return Err(CompileError::NotYet("optional parameters"));
    }
    if !function.more.is_empty() || function.takes_none {
        return Err(CompileError::NotYet("case-lambda"));
    }
    if !function.guards.is_empty() {
        return Err(CompileError::NotYet("a guard"));
    }
    if entry_params(function) > PARAMS_MAX as usize + 1 {
        return Err(CompileError::NotYet("more parameters than PARAMS_MAX"));
    }
    for block in function.blocks.iter() {
        for inst in block.insts.iter() {
            match inst {
                Inst::Const(..) | Inst::Upvalue(..) | Inst::Closures { .. } => {}
                Inst::Prim { prim, spread, .. } => check_prim(prim, *spread)?,
                Inst::Call { .. } => return Err(CompileError::NotYet("a call")),
                Inst::Take { .. } => return Err(CompileError::NotYet("a call that takes several values")),
                Inst::Caught { .. } | Inst::Pin { .. } | Inst::Store { .. } => return Err(CompileError::NotYet("a guard")),
            }
        }
        match &block.end {
            End::Jump(..) | End::Branch { .. } | End::Return(_) | End::Switch { .. } => {}
            End::ReturnAll(_) => return Err(CompileError::NotYet("returning several values")),
            End::TailCall { .. } => return Err(CompileError::NotYet("a call")),
            End::TailPrim { prim, spread, .. } => {
                check_prim(prim, *spread)?;
                return Err(CompileError::NotYet("an operation in tail position"));
            }
            End::Guard { .. } => return Err(CompileError::NotYet("a guard")),
        }
    }
    Ok(())
}

/// Fails with [`CompileError::NotYet`] if `prim` is an operation that this round cannot compile.
fn check_prim(prim: &Prim, spread: bool) -> Result<(), CompileError> {
    if spread {
        return Err(CompileError::NotYet("a spread intrinsic call"));
    }
    match prim {
        Prim::Intrinsic(Intrinsic::Values) => Err(CompileError::NotYet("several values")),
        Prim::Intrinsic(_) | Prim::Slot(..) => Ok(()),
        Prim::Request(_) => Err(CompileError::NotYet("a request")),
        Prim::Machine(_) => Err(CompileError::NotYet("a machine operation")),
        Prim::Host { .. } => Err(CompileError::NotYet("a host call")),
    }
}

/// The module's `init(root)`: returns 0 if the runtime's layout stamp differs from the module's, else stores the
/// runtime's addresses and the byte offset of root slot `root`, which holds the program vector, and returns 1.
fn init_function(convention: Convention, plan: &Plan) -> Function {
    let convention = convention.with_scratch(1);
    let mut function = Function::new(Scratch::LOCALS);
    let mut code = function.instructions();
    convention.paths.stamp_matches(&mut code);
    code.i32_eqz().if_(wasm_encoder::BlockType::Empty).i32_const(0).return_().end();
    convention.load(&mut code);
    code.call(Extra::RootWindow.index()).global_set(plan.roots);
    code.local_get(0).i32_const(8).i32_mul().global_set(plan.program);
    code.i32_const(1).end();
    function
}

/// The resume function of head `block` of function `index`: reloads the head's values from the record, lowers `sp` to
/// it, and goes on in the head's region function.
fn resume_function(convention: Convention, plan: &Plan, function: &l5::Function<'_, '_>, flow: &Flow, index: usize, block: u32) -> Function {
    let mut wasm = Function::new([]);
    let mut code = wasm.instructions();
    let count = if block == 0 {
        entry_params(function)
    } else {
        function.blocks[block as usize].params.len() + flow.live_in[block as usize].len()
    };
    for slot in 0..count as u32 {
        convention.record_value(&mut code, 0, ragwort_wasm_layout::RECORD_HEADER_SLOTS + slot);
    }
    convention.lower_sp(&mut code, 0);
    code.return_call(plan.regions[index][&block]);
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
