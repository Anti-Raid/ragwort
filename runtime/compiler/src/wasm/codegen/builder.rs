//! One module of compiled code for one or more forms. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
//!
//! The code generator writes each form with its final indices: a [`Builder`] knows how many functions, types, globals and
//! table slots the forms before it took, so the module needs no linking step and no Wasm is ever read back. Each form keeps
//! its own functions, globals, program vector and `init` export.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use crate::passes::l5::{self, End, Inst};
use crate::passes::{CompileError, Pipeline, Prim, SlotOp, ir};
use ragwort_common_core::ExpectedArity;
use crate::front::{MachineOp, Request};
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::vector::Vectors;
use ragwort_wasm_layout::{ARITY_OPTIONAL_MASK, ARITY_OPTIONAL_SHIFT, ARITY_REQUIRED_MASK, ARITY_REST, RECORD_HEADER_SLOTS};
use wasm_encoder::{
    ConstExpr, ElementSection, Elements, Encode, EntityType, ExportKind, ExportSection, Function, FunctionSection, GlobalSection,
    ImportSection, Module, RawSection, SectionId, TypeSection, ValType,
};

use super::flow::{Flow, Resume, Stop, UNREACHED};
use super::known::{Callee, Code, Defined, Known};
use super::{
    Constants, FIRST_TYPED_HOST, Handover, HostImports, INIT_TYPE, INTRINSIC_ROOM, INTRINSIC_TYPE, Imported, Needs, raise_function, setup_function, MAX_FLAT_HOST, MAX_REGION_PARAMS, OWN_GLOBALS, Plan, Prefix, Helper, Helpers, TYPED_HOST_MODULE,
    catch_function, check, check_function, collect_tail_resume_function, entry_params, function, init_function, receive_resume_function, resume_function,
};
use crate::wasm::{Convention, RUNTIME_MODULE};
use ragwort_wasm_layout::PARAMS_MAX;

/// The bit of a guard's `winders` word for `gcc_add_guard` that opts out of tracebacks. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
const QUIET_GUARD: u32 = 1 << 31;
/// The bit that asks for the calls that led to a raise which the guard catches, whatever the raised value is.
const TRACE_GUARD: u32 = 1 << 30;

/// The forms of a module, written into one module by [`Builder::finish`].
#[derive(Clone, Debug, PartialEq)]
pub struct Linked {
    /// The bytes of the module.
    pub bytes: Vec<u8>,
    /// The slots of the shared funcref table that the module takes, from its table base.
    pub table_size: u32,
    /// Each form, in the order that [`Builder::add`] took them.
    pub forms: Vec<LinkedForm>,
}

/// One form of a [`Linked`] module.
#[derive(Clone, Debug, PartialEq)]
pub struct LinkedForm {
    /// The table slot of the form's body, from the module's table base.
    pub root: u32,
    /// As [`super::Compiled::slots`].
    pub slots: u32,
    /// As [`super::Compiled::cells`].
    pub cells: u32,
    /// The table slots that the form's own functions take.
    pub table_size: u32,
    /// The export that runs the form's `init`, which takes the same argument and returns the same results.
    pub init: String,
}

/// The bytes that [`Builder::held_bytes`] counts for an item of a section other than code: more than any item the code generator
/// writes takes, such as a function type of eight parameters or an `init<k>` export.
const HELD_PER_ITEM: usize = 32;

/// The units of compile work that each byte of code costs. It pays for the machine code that the host makes of it, which takes much longer than the rest of
/// the compile and is not measured there.
const BYTE_WORK: u64 = 256;

/// How many of each kind of item the forms before a form took. A form's own items come after them.
#[derive(Clone, Copy, Default)]
struct Taken {
    functions: u32,
    types: u32,
    globals: u32,
    table: u32,
}

/// Writes the forms of one module, each with its final indices.
pub struct Builder {
    types: TypeSection,
    imports: ImportSection,
    globals: GlobalSection,
    convention: Convention,
    /// The type of each own function.
    declared: Vec<u32>,
    /// The encoded bodies of the own functions, in the same order.
    code: Vec<u8>,
    exports: ExportSection,
    /// The function of each table slot, from the table base.
    table: Vec<u32>,
    taken: Taken,
    forms: Vec<LinkedForm>,
    /// Typed `ragwort.host/<name>` imports declared before the first own function: `host_index -> (func_idx, arity)`.
    typed_hosts: HashMap<u16, (u32, u32)>,
    /// Number of typed host imports declared after `Prefix`.
    typed_imports: u32,
    /// Number of typed host function types declared after `INIT_TYPE`.
    typed_types: u32,
    /// The module's setup function, which every form's `init` calls, counted from the first own function. The first form
    /// writes it.
    setup: Option<u32>,
    /// The module's raise helper, counted from the first own function. The first form writes it, right after its `init`.
    raise: Option<u32>,
    /// The function of each of the module's helpers, counted from the first own function.
    helpers: BTreeMap<Helper, u32>,
    /// The intrinsics that the module imports.
    intrinsics: Imported,
    /// See [`Plan::framed`].
    framed: HashSet<u32>,
    /// The procedures that the forms so far store in module variables.
    defined: HashMap<u32, Defined>,
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

impl Builder {
    /// Returns a builder with no forms: the convention's types, imports and globals, which every form shares.
    pub fn new() -> Builder {
        let Prefix { types, imports, globals, convention } = Prefix::declare();
        Builder {
            types,
            imports,
            globals,
            convention,
            declared: Vec::new(),
            code: Vec::new(),
            exports: ExportSection::new(),
            table: Vec::new(),
            taken: Taken::default(),
            forms: Vec::new(),
            typed_hosts: HashMap::new(),
            typed_imports: 0,
            typed_types: 0,
            setup: None,
            raise: None,
            helpers: BTreeMap::new(),
            intrinsics: Imported::default(),
            framed: HashSet::new(),
            defined: HashMap::new(),
        }
    }

    /// Returns the number of forms added so far.
    pub fn len(&self) -> usize {
        self.forms.len()
    }

    /// Returns the bytes of the code of the forms added so far, which the builder holds outside the arena until it finishes.
    pub fn code_bytes(&self) -> usize {
        self.code.len()
    }

    /// Returns an upper estimate of the bytes that the builder holds outside the arena: its code, its table of functions, and
    /// `HELD_PER_ITEM` bytes for each type, global, function and export, whose sections give only a count.
    pub fn held_bytes(&self) -> usize {
        let items = self.types.len() as usize + self.globals.len() as usize + self.declared.len() + self.exports.len() as usize;
        let table = self.table.len().saturating_mul(size_of::<u32>());
        self.code.len().saturating_add(table).saturating_add(items.saturating_mul(HELD_PER_ITEM))
    }

    /// Takes the builder of a module that is complete, and leaves one for the next module of the same load, which knows the procedures of this one.
    pub(crate) fn take(&mut self) -> Builder {
        let mut builder = std::mem::take(self);
        self.defined = std::mem::take(&mut builder.defined);
        self.defined.retain(|_, defined| defined.leave());
        builder
    }

    /// Returns whether the module can import the intrinsics that a next form needs. A module without a form always can.
    pub(super) fn has_room(&self, needs: &Needs) -> bool {
        self.forms.is_empty() || self.intrinsics.has_room(needs)
    }

    /// Adds `program` as the next form, whose `init` is exported as `init`. Returns the form and its constants, as
    /// [`super::Compiled::constants`]. A compile that fails leaves the builder as it was. Fails with [`CompileError::TooLarge`] if
    /// the forms together call more intrinsics than a module has room for.
    #[cfg(test)]
    pub fn add<'gc>(&mut self, mc: &Mutation<'gc>, program: &l5::Program<'_, 'gc>, init: &str) -> Result<(LinkedForm, Vec<Value<'gc>>), CompileError> {
        let (form, constants, _) = self.add_with_hosts(mc, program, &Needs::of(mc, program)?, &ir::Origins::default(), init, HostImports { hosts: &[], only_used: false }, HashSet::new())?;
        Ok((form, constants))
    }

    /// Like [`Builder::add`], for a program that needs the intrinsics `needs`, also declaring typed `ragwort.host/<name>` imports from `hosts` before the first form.
    /// `fixed` are the module variables of the program that no code assigns. All forms with such variables must belong to one Ragwort module.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn add_with_hosts<'gc>(
        &mut self,
        mc: &Mutation<'gc>,
        program: &l5::Program<'_, 'gc>,
        needs: &Needs,
        origins: &ir::Origins<'gc>,
        init: &str,
        HostImports { hosts, only_used }: HostImports,
        fixed: HashSet<u32>,
    ) -> Result<(LinkedForm, Vec<Value<'gc>>, Vec<Handover<'gc>>), CompileError> {
        if !self.has_room(needs) {
            return Err(CompileError::TooLarge);
        }
        for function in program.functions.iter() {
            check(function)?;
        }
        let mut room = self.intrinsics.room;
        if self.forms.is_empty() {
            room = needs.0.len().max(INTRINSIC_ROOM);
        }
        // A flow depends on which calls are native, so that is decided first.
        let mut known = Known::of(mc, program, &fixed, &self.defined)?;
        let found = known.decide(mc, program)?;
        let mut flows = Vec::with_capacity(program.functions.len());
        for (index, (function, flow)) in program.functions.iter().zip(found).enumerate() {
            let flow = match flow {
                Some(flow) => flow,
                None => Flow::of(mc, function, |inst| known.native_call(index, inst).is_some())?,
            };
            flows.push(flow);
        }

        // Before the first own function is emitted, declare typed `ragwort.host/<name>` imports for fixed-arity host calls.
        let mut new_typed_hosts: Vec<(u16, &'static str, u32)> = Vec::new();
        let mut typed_map = self.typed_hosts.clone();
        let mut extra_imports = self.typed_imports;
        let mut extra_types = self.typed_types;
        if self.forms.is_empty() && self.typed_imports == 0 && !hosts.is_empty() {
            let used: Option<HashSet<u16>> = only_used.then(|| used_typed_hosts(program));
            let mut seen_names: HashSet<&'static str> = HashSet::new();
            let mut host_index: u16 = 0;
            for library in hosts {
                for def in *library {
                    if let ExpectedArity::Exactly(arity) = def.arity
                        && arity <= MAX_FLAT_HOST
                        && seen_names.insert(def.name)
                        && used.as_ref().is_none_or(|set| set.contains(&host_index))
                    {
                        let func_idx = FIRST_TYPED_HOST + extra_imports;
                        typed_map.insert(host_index, (func_idx, arity));
                        new_typed_hosts.push((host_index, def.name, arity));
                        extra_imports += 1;
                        extra_types += 1;
                    }
                    host_index = host_index.saturating_add(1);
                }
            }
        }

        let convention = self.convention;
        let taken = self.taken;
        let own_base = Self::first_own(extra_imports, room);
        let first_own = own_base + taken.functions;
        let first_type = INIT_TYPE + 1 + extra_types + taken.types;
        let roots = Convention::DECLARED_GLOBALS + taken.globals;
        let count = program.functions.len() as u32;
        let mut plan = Plan {
            regions: Vec::new(),
            resumes: Vec::new(),
            resume_functions: Vec::new(),
            guard_self: Vec::new(),
            receive_resume: None,
            collect_tail_resume: None,
            arities: Vec::new(),
            clauses: Vec::new(),
            typed_hosts: typed_map.clone(),
            region_types: HashMap::new(),
            roots,
            program: roots + 1,
            cells: roots + 2,
            table: taken.table,
            own_base,
            known,
            natives: Vec::new(),
            native_slots: vec![None; program.functions.len()],
            framed: self.framed.clone(),
            raise: 0,
            helpers: RefCell::default(),
            intrinsics: RefCell::new(Imported { first: FIRST_TYPED_HOST + extra_imports, room, ..self.intrinsics.clone() }),
        };
        // The parameter count of each region type that this form declares, in order.
        let mut region_params = Vec::new();
        // The init function first, then every region function, then resumes, guard catch shims, and shared shims.
        let mut next_function = first_own + 1;
        // The first form writes the raise helper right after its `init`, with a type of its own.
        let raise_type = match self.raise {
            Some(offset) => {
                plan.raise = own_base + offset;
                None
            }
            None => {
                plan.raise = next_function;
                next_function += 1;
                let ty = first_type + region_params.len() as u32;
                region_params.push(3);
                Some(ty)
            }
        };
        let mut uses_receive = false;
        let mut uses_tail_collect = false;
        for (function, flow) in program.functions.iter().zip(&flows) {
            let mut regions = HashMap::new();
            for &block in &flow.order {
                if !flow.is_head[block as usize] {
                    continue;
                }
                regions.insert(block, next_function);
                next_function += 1;
                if block != 0 {
                    let params = flow.node_params(function, block).len() + flow.live_in[block as usize].len();
                    if params > MAX_REGION_PARAMS {
                        return Err(CompileError::TooLarge);
                    }
                    if let std::collections::hash_map::Entry::Vacant(entry) = plan.region_types.entry(params) {
                        entry.insert(first_type + region_params.len() as u32);
                        region_params.push(params);
                    }
                }
            }
            plan.regions.push(regions);
            for block in function.blocks.iter() {
                for inst in block.insts.iter() {
                    if matches!(inst, Inst::Prim { prim: Prim::Request(Request::Receive), .. }) {
                        uses_receive = true;
                    }
                }
                match &block.end {
                    End::TailPrim { prim: Prim::Request(Request::Receive), .. } => uses_receive = true,
                    End::TailPrim { prim: Prim::Request(request), .. } if request.makes_list() => uses_tail_collect = true,
                    _ => {}
                }
            }
            let required = function.params.len().checked_sub(function.optional as usize).ok_or(CompileError::TooLarge)?;
            if required > ARITY_REQUIRED_MASK as usize || function.optional > ARITY_OPTIONAL_MASK {
                return Err(CompileError::TooLarge);
            }
            let mut arity = (required as u32) | (function.optional << ARITY_OPTIONAL_SHIFT);
            if function.rest.is_some() {
                arity |= ARITY_REST;
            }
            plan.arities.push(arity);
        }
        // The native variants follow the regions, one for each function that a call runs natively. The runtime finds the variant of a
        // closure's function by its table slot, for the calls that do not know their callee.
        let mut called = vec![false; program.functions.len()];
        // A form made from bytecode does not make the closures of its functions, so this goes by the functions. Each clause of a `case-lambda` is one.
        let mut closed = Vec::with_capacity(program.functions.len());
        for (index, function) in program.functions.iter().enumerate() {
            closed.push(plan.known.is_native(index) && !function.takes_none && plan.arities[index] <= PARAMS_MAX);
        }
        for (called, &closed) in called.iter_mut().zip(&closed) {
            *called = closed;
        }
        for (index, function) in program.functions.iter().enumerate() {
            for inst in function.blocks.iter().flat_map(|block| block.insts.iter()) {
                if let Some((Callee::Own(callee), _)) = plan.known.native_call(index, inst) {
                    called[callee as usize] = true;
                }
            }
            for block in function.blocks.iter().filter(|_| plan.known.is_native(index)) {
                if let End::TailCall { f, args } = &block.end
                    && let Some((Callee::Own(callee), _)) = plan.known.native_callee(index, *f, args.len())
                {
                    called[callee as usize] = true;
                }
            }
        }
        for (index, function) in program.functions.iter().enumerate() {
            for inst in function.blocks.iter().flat_map(|block| block.insts.iter()) {
                if let Inst::Prim { prim: Prim::Slot(SlotOp::Store | SlotOp::StoreChecked, slot), args, .. } = inst
                    && let Some(&value) = args.first()
                    && let Some(stored) = plan.known.closure(index, value)
                    && !closed[stored as usize]
                    && !program.functions[stored as usize].more.iter().any(|&clause| closed[clause as usize])
                {
                    plan.framed.insert(*slot);
                }
            }
        }
        for &called in &called {
            let native = called.then(|| {
                next_function += 1;
                next_function - 1
            });
            plan.natives.push(native);
        }
        let mut next_slot = taken.table + count;
        for flow in &flows {
            let mut resumes = HashMap::new();
            let mut resume_functions = HashMap::new();
            for &block in &flow.order {
                if flow.is_head[block as usize] && !matches!(flow.nodes[block as usize].resume, Resume::Caught | Resume::Cut) {
                    resumes.insert(block, next_slot);
                    resume_functions.insert(block, next_function);
                    next_slot += 1;
                    next_function += 1;
                }
            }
            plan.resumes.push(resumes);
            plan.resume_functions.push(resume_functions);
        }
        // Guard catch shims: one self-catch shim per reached guard (for direct raises/faults) and one per guarded call continuation.
        let mut guard_regs: Vec<(u32, u32, u32)> = Vec::new();
        let mut self_shims: Vec<(usize, u32, u32)> = Vec::new();
        for (index, (function, flow)) in program.functions.iter().zip(&flows).enumerate() {
            let mut slots = vec![None; function.guards.len()];
            for (guard_idx, guard) in function.guards.iter().enumerate() {
                let handler_node = flow.entry_node[guard.handler.0 as usize];
                if flow.rank[handler_node as usize] == UNREACHED {
                    continue;
                }
                let slot = next_slot;
                let func = next_function;
                next_slot += 1;
                next_function += 1;
                slots[guard_idx] = Some(slot);
                let winders = winders_slot(&flow.live_into(handler_node), guard_winders(function, guard_idx as u32)) | trace_bits(function, guard);
                guard_regs.push((slot, slot, winders));
                self_shims.push((index, handler_node, func));
            }
            plan.guard_self.push(slots);
        }
        for (index, (function, flow)) in program.functions.iter().zip(&flows).enumerate() {
            for &node in &flow.order {
                if !flow.is_head[node as usize] || matches!(flow.nodes[node as usize].resume, Resume::Pause | Resume::Caught | Resume::Cut) {
                    continue;
                }
                let Some(guard_idx) = function.blocks[flow.nodes[node as usize].block as usize].guard else { continue };
                let Some(catch_slot) = plan.guard_self[index][guard_idx as usize] else { continue };
                let resume_slot = plan.resumes[index][&node];
                let winders = winders_slot(&flow.live_in[node as usize], guard_winders(function, guard_idx)) | trace_bits(function, &function.guards[guard_idx as usize]);
                guard_regs.push((resume_slot, catch_slot, winders));
            }
        }
        let receive_fn = uses_receive.then(|| {
            let slot = next_slot;
            let func = next_function;
            next_slot += 1;
            next_function += 1;
            plan.receive_resume = Some(slot);
            func
        });
        let collect_tail_fn = uses_tail_collect.then(|| {
            let slot = next_slot;
            let func = next_function;
            next_slot += 1;
            next_function += 1;
            plan.collect_tail_resume = Some(slot);
            func
        });

        for (slot, &closed) in plan.native_slots.iter_mut().zip(&closed) {
            if closed {
                *slot = Some(next_slot);
                next_slot += 1;
            }
        }

        // The helpers that this form adds follow all of these. Its emitters find out which.
        let mut helpers = Helpers { next: next_function, ..Helpers::default() };
        for (&helper, &offset) in &self.helpers {
            helpers.functions.insert(helper, own_base + offset);
        }
        plan.helpers = RefCell::new(helpers);

        // The form's functions are written aside and added to the module only once all of them compiled.
        let mut declared = vec![INIT_TYPE];
        if let Some(ty) = raise_type {
            declared.push(ty);
        }
        let mut constants = Constants::default();
        for (index, function) in program.functions.iter().enumerate() {
            if !function.takes_none && function.more.is_empty() {
                plan.clauses.push(None);
                continue;
            }
            let mut entries = Vec::new();
            if !function.takes_none {
                entries.push((index as u32, plan.arities[index]));
                for &clause_idx in function.more.iter() {
                    entries.push((clause_idx, plan.arities[clause_idx as usize]));
                }
            }
            let const_idx = constants.add_clauses(mc, &entries)?;
            plan.clauses.push(Some(const_idx));
        }
        let mut native_raise = None;
        if plan.natives.iter().any(Option::is_some) {
            native_raise = plan.helpers.borrow_mut().function(Helper::RaiseFromNative);
        }
        let mut slots = 0;
        let mut cells = 0;
        // The init function goes first, but it asks for the cells that the regions use, so it is emitted after them.
        let mut regions = Vec::new();
        let mut written = 0;
        // The native variants come after the regions, but they are emitted first: the entry of such a function only calls its variant.
        let mut natives = Vec::new();
        for (index, (function, flow)) in program.functions.iter().zip(&flows).enumerate() {
            if plan.natives[index].is_none() {
                continue;
            }
            let values = function::Values::with_lazy(mc, function, flow)?;
            let mut emitter = function::Emitter::new(mc, convention, &plan, &mut constants, origins, function, &values, flow, index, 0, cells, true)?;
            let native = emitter.region()?;
            check_function(native.byte_len())?;
            written += native.byte_len();
            Pipeline::admit_bytes(mc, written, native.byte_len())?;
            slots = slots.max(emitter.slots());
            cells += emitter.cells();
            natives.push(native);
        }
        for (index, (function, flow)) in program.functions.iter().zip(&flows).enumerate() {
            let values = function::Values::with_lazy(mc, function, flow)?;
            for &block in &flow.order {
                if !flow.is_head[block as usize] {
                    continue;
                }
                let ty = if block == 0 {
                    convention.types.calls[entry_params(function) - 1]
                } else {
                    let params = flow.node_params(function, block).len() + flow.live_in[block as usize].len();
                    plan.region_types[&params]
                };
                declared.push(ty);
                if let (Some(native), Some(raise)) = (plan.natives[index], native_raise) {
                    let entry = super::native_entry(convention, entry_params(function) as u32, native, raise);
                    written += entry.byte_len();
                    regions.push(entry);
                    continue;
                }
                let mut emitter = function::Emitter::new(mc, convention, &plan, &mut constants, origins, function, &values, flow, index, block, cells, false)?;
                let region = emitter.region()?;
                check_function(region.byte_len())?;
                // The emitter's work is about one unit for each byte that it wrote, and the module holds every byte so far.
                written += region.byte_len();
                Pipeline::admit_bytes(mc, written, region.byte_len())?;
                slots = slots.max(emitter.slots());
                cells += emitter.cells();
                regions.push(region);
            }
        }
        for (index, function) in program.functions.iter().enumerate() {
            if plan.natives[index].is_some() {
                declared.push(convention.types.calls[entry_params(function) - 1]);
            }
        }
        regions.extend(natives);
        // The sites vector: the definition of each function at its entry slot, and the call of each call's continuation at
        // its resume slot.
        let table_len = next_slot - plan.table;
        let mut slot_entries = vec![Value::FALSE; table_len as usize];
        for (index, function) in program.functions.iter().enumerate() {
            slot_entries[index] = constants.site_entry(mc, origins, index, function, 0)?;
        }
        for (index, (function, flow)) in program.functions.iter().zip(&flows).enumerate() {
            for node in &flow.nodes {
                let Stop::Call { inst, next } = node.stop else { continue };
                let Some(&slot) = plan.resumes[index].get(&next) else { continue };
                let site = function.blocks[node.block as usize].sites.get(inst).copied().unwrap_or(0);
                slot_entries[(slot - plan.table) as usize] = constants.site_entry(mc, origins, index, function, site)?;
            }
        }
        for (function, slot) in (0..).zip(&plan.native_slots) {
            if let Some(slot) = slot {
                slot_entries[(slot - plan.table) as usize] = Value::fixnum(function).ok_or(CompileError::TooLarge)?;
            }
        }
        let mut handovers = Vec::new();
        for (index, (function, flow)) in program.functions.iter().zip(&flows).enumerate() {
            handovers.append(&mut Handover::of(mc, function, flow, &plan.resumes[index], index, taken.table + count - 1)?);
        }
        mc.spend_work(u64::from(table_len))?;
        let sites = Vectors::new(mc).immutable_from_slice(&slot_entries).map_err(|_| CompileError::OutOfMemory)?.value(mc);
        let sites_item = ragwort_wasm_layout::PROGRAM_CONSTANTS + constants.index(mc, sites)?;
        let helpers = plan.helpers.take();
        let intrinsics = plan.intrinsics.take();
        if intrinsics.used.len() > intrinsics.room {
            return Err(CompileError::InvalidIrFound("a call of an intrinsic that its form does not name"));
        }
        next_function = helpers.next;
        let mut bodies: Vec<Function> = Vec::with_capacity(regions.len() * 2 + self_shims.len() + 3);
        // The setup that every form's `init` shares is written by the first form, after its other functions.
        let (setup, new_setup) = match self.setup {
            Some(offset) => (own_base + offset, false),
            None => (next_function, true),
        };
        bodies.push(init_function(convention, &plan, cells, &guard_regs, (table_len, sites_item), setup));
        if raise_type.is_some() {
            bodies.push(raise_function(convention));
        }
        bodies.extend(regions);
        let mut table = Vec::new();
        for regions in &plan.regions {
            table.push(regions[&0]);
        }
        for (index, (function, flow)) in program.functions.iter().zip(&flows).enumerate() {
            for &block in &flow.order {
                if !flow.is_head[block as usize] || matches!(flow.nodes[block as usize].resume, Resume::Caught | Resume::Cut) {
                    continue;
                }
                declared.push(convention.types.resume);
                bodies.push(resume_function(convention, &plan, function, flow, index, block));
                table.push(plan.resume_functions[index][&block]);
            }
        }
        for &(index, handler_node, func) in &self_shims {
            let flow = &flows[index];
            declared.push(convention.types.resume);
            bodies.push(catch_function(convention, plan.regions[index][&handler_node], &flow.live_into(handler_node), &flow.live_in[handler_node as usize]));
            table.push(func);
        }
        if let Some(func) = receive_fn {
            declared.push(convention.types.resume);
            bodies.push(receive_resume_function(convention));
            table.push(func);
        }
        if let Some(func) = collect_tail_fn {
            declared.push(convention.types.resume);
            bodies.push(collect_tail_resume_function(convention));
            table.push(func);
        }
        for (slot, native) in plan.native_slots.iter().zip(&plan.natives) {
            if let (Some(_), Some(native)) = (slot, native) {
                table.push(*native);
            }
        }

        for &helper in &helpers.added {
            declared.push(first_type + region_params.len() as u32);
            region_params.push(helper.params());
            bodies.push(helper.function(convention));
        }

        let written: usize = bodies.iter().map(Function::byte_len).sum();
        mc.spend_work((written as u64).saturating_mul(BYTE_WORK))?;

        if new_setup {
            declared.push(INIT_TYPE);
            bodies.push(setup_function(convention));
            self.setup = Some(next_function - own_base);
            next_function += 1;
        }

        if !new_typed_hosts.is_empty() {
            for (offset, &(_, name, arity)) in (0u32..).zip(&new_typed_hosts) {
                let ty_idx = INIT_TYPE + 1 + offset;
                self.types.ty().function(vec![ValType::I64; arity as usize], [ValType::I32, ValType::I64]);
                self.imports.import(TYPED_HOST_MODULE, name, EntityType::Function(ty_idx));
            }
            self.typed_hosts = typed_map;
            self.typed_imports = extra_imports;
            self.typed_types = extra_types;
        }

        let mut codes = Vec::with_capacity(program.functions.len());
        for (index, (regions, native)) in plan.regions.iter().zip(&plan.natives).enumerate() {
            codes.push(Code {
                entry: regions[&0] - own_base,
                native: native.map(|native| native - own_base),
                calls: plan.known.native_calls(index),
                shared: plan.native_slots[index].is_some(),
            });
        }
        self.defined.extend(plan.known.defined(&codes));
        self.raise = Some(plan.raise - own_base);
        self.framed = plan.framed;
        self.intrinsics = intrinsics;
        for (helper, function) in helpers.functions {
            self.helpers.insert(helper, function - own_base);
        }
        for params in &region_params {
            self.types.ty().function(vec![ValType::I64; *params], [ValType::I64]);
        }
        Prefix::own_globals(&mut self.globals);
        self.declared.extend(declared);
        for body in &bodies {
            body.encode(&mut self.code);
        }
        self.table.extend(table);
        self.exports.export(init, ExportKind::Func, first_own);
        let table_size = next_slot - taken.table;
        let form = LinkedForm { root: taken.table + count - 1, slots, cells, table_size, init: init.to_string() };
        self.forms.push(form.clone());
        self.taken = Taken {
            functions: next_function - own_base,
            types: taken.types + region_params.len() as u32,
            globals: taken.globals + OWN_GLOBALS,
            table: next_slot,
        };
        Ok((form, constants.values, handovers))
    }

    /// Returns the index of the first own function of a module with `typed_imports` typed host imports and room for `room`
    /// intrinsics.
    fn first_own(typed_imports: u32, room: usize) -> u32 {
        FIRST_TYPED_HOST + typed_imports + room as u32
    }

    /// Writes the module of every form added.
    ///
    /// The own functions were numbered as if the module imported as many intrinsics as it has room for. Empty functions take the
    /// numbers that are left, since an import would cost every instance of the module memory and time.
    pub fn finish(mut self) -> Linked {
        for intrinsic in &self.intrinsics.used {
            self.imports.import(RUNTIME_MODULE, intrinsic.export(), EntityType::Function(INTRINSIC_TYPE));
        }
        let mut functions = FunctionSection::new();
        let mut code = Vec::new();
        let unused = self.intrinsics.room - self.intrinsics.used.len();
        (unused + self.declared.len()).encode(&mut code);
        for _ in 0..unused {
            functions.function(INTRINSIC_TYPE);
            let mut empty = Function::new([]);
            empty.instructions().unreachable().end();
            empty.encode(&mut code);
        }
        for ty in &self.declared {
            functions.function(*ty);
        }
        code.extend_from_slice(&self.code);
        // The code is not held twice while the module is written.
        self.code = Vec::new();
        let mut elements = ElementSection::new();
        let table_size = self.taken.table;
        elements.active(Some(self.convention.table), &ConstExpr::global_get(self.convention.table_base), Elements::Functions(self.table.into()));
        let mut module = Module::new();
        module
            .section(&self.types)
            .section(&self.imports)
            .section(&functions)
            .section(&self.globals)
            .section(&self.exports)
            .section(&elements)
            .section(&RawSection { id: SectionId::Code.into(), data: &code });
        Linked { bytes: module.finish(), table_size, forms: self.forms }
    }
}

/// Returns the saved winders SSA value of guard `guard` in `function`, if any.
fn guard_winders(function: &l5::Function<'_, '_>, guard: u32) -> Option<l5::Val> {
    let handler_block = function.guards[guard as usize].handler.0 as usize;
    match function.blocks[handler_block].insts.first() {
        Some(Inst::Caught { winders, .. }) => *winders,
        _ => None,
    }
}

/// Returns the bits of a guard's `winders` word for `gcc_add_guard` that say which calls to record. The handler asks for those of
/// every raised value with [`MachineOp::CaughtTrace`], which is gone if the handler cannot raise the value again.
fn trace_bits(function: &l5::Function<'_, '_>, guard: &l5::Guard) -> u32 {
    let handler = &function.blocks[guard.handler.0 as usize];
    if handler.insts.iter().any(|inst| matches!(inst, Inst::Prim { prim: Prim::Machine(MachineOp::CaughtTrace), .. })) {
        TRACE_GUARD
    } else if guard.traced {
        0
    } else {
        QUIET_GUARD
    }
}

/// Returns the record slot of `winders` within `saved_live`, or `0` if the guard saved no winders.
fn winders_slot(saved_live: &[l5::Val], winders: Option<l5::Val>) -> u32 {
    match winders {
        Some(value) => saved_live.iter().position(|&saved| saved == value).map_or(0, |pos| RECORD_HEADER_SLOTS + pos as u32),
        None => 0,
    }
}

/// Collects the indices of fixed-arity (`<= MAX_FLAT_HOST`) non-spread host calls invoked in `program`.
fn used_typed_hosts(program: &l5::Program<'_, '_>) -> HashSet<u16> {
    let mut used = HashSet::new();
    for function in program.functions.iter() {
        for block in function.blocks.iter() {
            for inst in block.insts.iter() {
                if let Inst::Prim { prim: Prim::Host { index, arity: ExpectedArity::Exactly(n), .. }, args, spread: false, .. } = inst
                    && *n <= MAX_FLAT_HOST
                    && args.len() == *n as usize
                {
                    used.insert(*index);
                }
            }
            if let End::TailPrim { prim: Prim::Host { index, arity: ExpectedArity::Exactly(n), .. }, args, spread: false } = &block.end
                && *n <= MAX_FLAT_HOST
                && args.len() == *n as usize
            {
                used.insert(*index);
            }
        }
    }
    used
}
