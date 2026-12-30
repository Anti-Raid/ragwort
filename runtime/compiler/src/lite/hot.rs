//! Compiles functions that already run as bytecode, so that a running program can go on in compiled code.

use ragwort_common_alloc::Arena;
use ragwort_common_core::host::HostDef;
use ragwort_common_core::objects::Module;
use ragwort_common_core::packed::Packed;
use ragwort_common_types::gc::{Gc, Mutation, Slots, Value};
use ragwort_common_types::vector::AnyVector;
use ragwort_wasm_layout::lite::{LiteBody, LiteSites};
use ragwort_wasm_layout::objects::{LiteCode, LiteCodeFields};

use super::emit::Constant;
use super::handover::Handovers;
use super::lift::{Lift, Source};
use super::op::Op;
use crate::compiler::OpenModule;
use crate::front::hash::HashMap;
use crate::front::ir::Origins;
use crate::front::{CompileError, Position};
use crate::passes::{Pipeline, l5};
use crate::wasm::codegen;

/// The units of compile work that an operation or a constant costs here.
const ITEM_WORK: u64 = 8;

/// The most bytes of compiled code that a form may have for each of its operations, and besides them. Ordinary functions have 100 to 500 for each. More means that
/// the code saves many variables at each call, which bytecode does not do, so such functions stay bytecode.
const OP_BYTES: usize = 1 << 10;
const FORM_BYTES: usize = 128 << 10;

/// A form of a module of compiled code, made from bytecode functions of one module of the program.
pub struct HotForm<'gc> {
    /// The form's program value. Its body does nothing.
    pub program: Value<'gc>,
    pub module: Gc<'gc, Module>,
    pub functions: Vec<HotFunction<'gc>>,
}

/// A function of a [`HotForm`].
pub struct HotFunction<'gc> {
    pub code: Gc<'gc, LiteCode>,
    /// How many slots before the body of the form the function table has its first clause. The later clauses come before the first one.
    pub before: u32,
    pub handovers: Option<Handovers<'gc>>,
}

impl<'gc> HotForm<'gc> {
    /// Compiles `functions`, which belong to one module, and the functions inside them as the next form of `open`. No function of the list may be inside
    /// another one. Fails with [`CompileError::TooLarge`] if the code is out of proportion to the bytecode, and `open` cannot be used any more.
    pub(crate) fn compile(
        mc: &Mutation<'gc>,
        pipeline: Pipeline<'_>,
        functions: &[Gc<'gc, LiteCode>],
        hosts: &'static [&'static [HostDef]],
        open: &mut OpenModule,
    ) -> Result<HotForm<'gc>, CompileError> {
        let module = functions.first().and_then(|code| code.module(mc)).ok_or(CompileError::InvalidIrFound("a form without a function"))?;
        let stored = Stored::gather(mc, functions)?;
        let sources = stored.sources(mc)?;
        let trees = Arena::new();
        let lift = Lift::new(&trees, mc, &sources, hosts);
        let (mut program, first) = lift.program()?;
        program.functions.push(l5::Function::idle(&trees));
        #[cfg(debug_assertions)]
        program.check();
        Pipeline::admit_bytes(mc, trees.used(), trees.used())?;
        pipeline.optimize_l5(&mut program);
        program.unbox(mc, &trees)?;
        program.pack(mc, &trees)?;
        let body = program.functions.len() as u32 - 1;
        let before = open.builder.code_bytes();
        let (program, handovers) = codegen::add_form(mc, &program, &stored.origins, hosts, open)?;
        let ops: usize = sources.iter().map(|source| source.body.ops.len()).sum();
        if open.builder.code_bytes() - before > ops * OP_BYTES + FORM_BYTES {
            return Err(CompileError::TooLarge);
        }
        let mut functions = Vec::with_capacity(stored.codes.len());
        let mut rest = handovers.as_slice();
        // The functions of the form are in the opposite order, and those of the later clauses of one come right before its first clause.
        for (number, code) in stored.codes.iter().enumerate() {
            let start = first.get(number + 1).map_or(0, |&inner| inner + 1);
            let (others, own) = rest.split_at(rest.partition_point(|call| call.function < start));
            rest = others;
            functions.push(HotFunction { code: *code, before: body - first[number], handovers: Handovers::new(mc, own.iter())? });
        }
        Ok(HotForm { program, module, functions })
    }
}

/// Functions as the arena holds them, in the form that the emitter gives them.
struct Stored<'gc> {
    /// A function comes before the ones inside it.
    codes: Vec<Gc<'gc, LiteCode>>,
    constants: Vec<Vec<Constant<'gc>>>,
    sites: Vec<Vec<(u32, u32)>>,
    /// The numbers of the functions are their lambda IDs here.
    origins: Origins<'gc>,
}

impl<'gc> Stored<'gc> {
    fn gather(mc: &Mutation<'gc>, functions: &[Gc<'gc, LiteCode>]) -> Result<Self, CompileError> {
        let mut stored = Stored { codes: functions.to_vec(), constants: Vec::new(), sites: Vec::new(), origins: Origins::default() };
        let mut next = 0;
        while let Some(&code) = stored.codes.get(next) {
            let body = Self::body(mc, code)?;
            mc.spend_work((body.ops.len() + code.items(mc).len()) as u64 * ITEM_WORK)?;
            let constants = stored.constants_of(mc, code, body)?;
            stored.constants.push(constants);
            let sites = match &body.sites {
                Some(sites) => stored.describe(mc, next as u32, code, sites),
                None => Vec::new(),
            };
            stored.sites.push(sites);
            next += 1;
        }
        Ok(stored)
    }

    fn body(mc: &Mutation<'gc>, code: Gc<'gc, LiteCode>) -> Result<&'gc LiteBody, CompileError> {
        code.body(mc).ok_or(CompileError::InvalidIrFound("a function without its operations"))
    }

    /// Returns the constants of `code`, and adds the functions inside it.
    fn constants_of(&mut self, mc: &Mutation<'gc>, code: Gc<'gc, LiteCode>, body: &LiteBody) -> Result<Vec<Constant<'gc>>, CompileError> {
        let items = code.items(mc);
        let count = body.sites.as_ref().map_or(items.len(), |sites| sites.values as usize);
        let mut constants = Vec::with_capacity(count);
        for index in 0..count {
            let value = items.get(index);
            constants.push(match value.downcast::<LiteCode>(mc) {
                Some(inner) => {
                    self.codes.push(inner);
                    Constant::Code(self.codes.len() - 1)
                }
                None => Constant::Value(value),
            });
        }
        for op in body.ops.iter().filter_map(|word| Op::unpack(*word)) {
            let (Op::FindEqv { keys, .. } | Op::FindEqual { keys, .. }) = op else { continue };
            let vector = AnyVector::of(items.get(keys as usize)).ok_or(CompileError::InvalidIrFound("a search without keys"))?;
            let mut values = Vec::with_capacity(vector.len(mc));
            for index in 0..vector.len(mc) {
                values.extend(vector.get(mc, index));
            }
            mc.spend_work(values.len() as u64 * ITEM_WORK)?;
            constants[keys as usize] = Constant::Keys(values);
        }
        Ok(constants)
    }

    /// Adds what `sites` says about `code`, function `number`, to the origins. Returns the sites of its operations.
    fn describe(&mut self, mc: &Mutation<'gc>, number: u32, code: Gc<'gc, LiteCode>, sites: &LiteSites) -> Vec<(u32, u32)> {
        let values = Places { items: code.items(mc), first: sites.values as usize };
        let own = values.place(LiteSites::SOURCE, sites.offset);
        let name = values.get(LiteSites::NAME);
        // `#f` stands for a name or a source that is not known.
        let name = Some(name).filter(|name| *name != Value::FALSE);
        let own = Some(own).filter(|own| own.source != Value::FALSE);
        self.origins.describe(number, name, own);
        let mut numbers = HashMap::default();
        numbers.insert(0, 0);
        for (call, position) in sites.inlined.iter().zip(1u16..) {
            let around = numbers.get(&call.outer).copied().unwrap_or(0);
            let at = self.origins.sites.add_in(values.place(call.source, call.offset), around);
            numbers.insert(position, self.origins.sites.inline(values.get(call.name), at));
        }
        let mut starts = Vec::with_capacity(sites.rows.len());
        for row in &sites.rows {
            let inlined = numbers.get(&row.inlined).copied().unwrap_or(0);
            starts.push((row.start, self.origins.sites.add_in(values.place(row.source, row.offset), inlined)));
        }
        starts
    }

    fn sources(&self, mc: &Mutation<'gc>) -> Result<Vec<Source<'_, 'gc>>, CompileError> {
        let mut sources = Vec::with_capacity(self.codes.len());
        for (number, code) in self.codes.iter().enumerate() {
            sources.push(Source {
                body: Self::body(mc, *code)?,
                constants: &self.constants[number],
                lambda: Some(number as u32),
                sites: &self.sites[number],
            });
        }
        Ok(sources)
    }
}

/// The names and sources of a function's [`LiteSites`].
struct Places<'gc> {
    items: Slots<'gc>,
    first: usize,
}

impl<'gc> Places<'gc> {
    fn get(&self, number: u16) -> Value<'gc> {
        self.items.get(self.first + number as usize)
    }

    fn place(&self, source: u16, offset: u32) -> Position<'gc> {
        Position { source: self.get(source), offset }
    }
}
