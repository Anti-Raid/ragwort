//! One module of compiled code for one or more forms. See `ABI.md`, section 4.18.
//!
//! The code generator writes each form with its final indices: a [`Builder`] knows how many functions, types, globals and
//! table slots the forms before it took, so the module needs no linking step and no Wasm is ever read back. Each form keeps
//! its own functions, globals, program vector and `init` export.

use std::collections::HashMap;

use ragwort_common_compiler::l5;
use ragwort_common_compiler::{CompileError, Pipeline};
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_wasm_layout::ARITY_REST;
use wasm_encoder::{
    CodeSection, ConstExpr, ElementSection, Elements, ExportKind, ExportSection, Function, FunctionSection, GlobalSection,
    ImportSection, Module, TypeSection, ValType,
};

use super::flow::Flow;
use super::{Constant, Constants, FIRST_OWN, INIT_TYPE, MAX_REGION_PARAMS, OWN_GLOBALS, Plan, Prefix, check, entry_params, function};
use super::{init_function, resume_function};
use crate::Convention;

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
    /// The constants of the form's program vector, as [`super::Compiled::constants`].
    pub constants: Vec<Constant>,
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
    declared: FunctionSection,
    code: CodeSection,
    exports: ExportSection,
    /// The function of each table slot, from the table base.
    table: Vec<u32>,
    taken: Taken,
    forms: Vec<LinkedForm>,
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
            declared: FunctionSection::new(),
            code: CodeSection::new(),
            exports: ExportSection::new(),
            table: Vec::new(),
            taken: Taken::default(),
            forms: Vec::new(),
        }
    }

    /// Returns the number of forms added so far.
    pub fn len(&self) -> usize {
        self.forms.len()
    }

    /// Returns whether no form was added.
    pub fn is_empty(&self) -> bool {
        self.forms.is_empty()
    }

    /// Adds `program` as the next form, whose `init` is exported as `init`. Returns the form and the value of each of its
    /// constants, in the order of [`LinkedForm::constants`]. A compile that fails leaves the builder as it was.
    pub fn add<'gc>(&mut self, mc: &Mutation<'gc>, program: &l5::Program<'_, 'gc>, init: &str) -> Result<(LinkedForm, Vec<Value<'gc>>), CompileError> {
        let mut flows = Vec::with_capacity(program.functions.len());
        for function in program.functions.iter() {
            check(function)?;
            flows.push(Flow::of(mc, function)?);
        }

        let convention = self.convention;
        let taken = self.taken;
        let first_own = FIRST_OWN + taken.functions;
        let first_type = INIT_TYPE + 1 + taken.types;
        let roots = Convention::DECLARED_GLOBALS + taken.globals;
        let count = program.functions.len() as u32;
        let mut plan = Plan {
            regions: Vec::new(),
            resumes: Vec::new(),
            resume_functions: Vec::new(),
            arities: Vec::new(),
            region_types: HashMap::new(),
            roots,
            program: roots + 1,
            cells: roots + 2,
            table: taken.table,
        };
        // The parameter count of each region type that this form declares, in order.
        let mut region_params = Vec::new();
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
                        entry.insert(first_type + region_params.len() as u32);
                        region_params.push(params);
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
        let mut next_slot = taken.table + count;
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

        // The form's functions are written aside and added to the module only once all of them compiled.
        let mut declared = vec![INIT_TYPE];
        let mut constants = Constants::new();
        let mut slots = 0;
        let mut cells = 0;
        // The init function goes first, but it asks for the cells that the regions use, so it is emitted after them.
        let mut regions = Vec::new();
        let mut written = 0;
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
                declared.push(ty);
                let mut emitter = function::Emitter::new(mc, convention, &plan, &mut constants, function, flow, index, block, cells)?;
                let region = emitter.region()?;
                // The emitter's work is about one unit for each byte that it wrote, and the module holds every byte so far.
                written += region.byte_len();
                Pipeline::admit_bytes(mc, written, region.byte_len())?;
                slots = slots.max(emitter.slots());
                cells += emitter.cells();
                regions.push(region);
            }
        }
        let mut bodies: Vec<Function> = Vec::with_capacity(regions.len() * 2 + 1);
        bodies.push(init_function(convention, &plan, cells));
        bodies.extend(regions);
        let mut table = Vec::new();
        for regions in &plan.regions {
            table.push(regions[&0]);
        }
        for (index, (function, flow)) in program.functions.iter().zip(&flows).enumerate() {
            for &block in &flow.order {
                if !flow.is_head[block as usize] {
                    continue;
                }
                declared.push(convention.types.resume);
                bodies.push(resume_function(convention, &plan, function, flow, index, block));
                table.push(plan.resume_functions[index][&block]);
            }
        }

        for params in &region_params {
            self.types.ty().function(vec![ValType::I64; *params], [ValType::I64]);
        }
        Prefix::own_globals(&mut self.globals);
        for ty in declared {
            self.declared.function(ty);
        }
        for body in &bodies {
            self.code.function(body);
        }
        self.table.extend(table);
        self.exports.export(init, ExportKind::Func, first_own);
        let table_size = next_slot - taken.table;
        let form = LinkedForm { constants: constants.list, root: taken.table + count - 1, slots, cells, table_size, init: init.to_string() };
        self.forms.push(form.clone());
        self.taken = Taken {
            functions: next_function - FIRST_OWN,
            types: taken.types + region_params.len() as u32,
            globals: taken.globals + OWN_GLOBALS,
            table: next_slot,
        };
        Ok((form, constants.values))
    }

    /// Writes the module of every form added.
    pub fn finish(self) -> Linked {
        let mut elements = ElementSection::new();
        let table_size = self.taken.table;
        elements.active(Some(self.convention.table), &ConstExpr::global_get(self.convention.table_base), Elements::Functions(self.table.into()));
        let mut module = Module::new();
        module
            .section(&self.types)
            .section(&self.imports)
            .section(&self.declared)
            .section(&self.globals)
            .section(&self.exports)
            .section(&elements)
            .section(&self.code);
        Linked { bytes: module.finish(), table_size, forms: self.forms }
    }
}
