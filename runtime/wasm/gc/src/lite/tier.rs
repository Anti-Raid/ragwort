//! Going on in compiled code: finds the bytecode functions that run the most, compiles their chunks and those of the functions that they call, and
//! puts the compiled code in their place. Each [`Chunk`] becomes a module of its own, so that tenants which run the same source share the machine code.
//!
//! The loop looks at the collector once in [`TICKS`](super::TICKS) calls and rounds. It then counts the function that runs, so that counting costs
//! nothing in between. A function that was counted [`HOT`] times is in the list of the root [`HOT_CODE`](crate::HOT_CODE) until the host asks
//! for it with `gch_hot_code`.
//!
//! The host links the compiled code in `gch_install_code`, which puts the entries of the compiled functions into the slots of the bytecode ones.
//! So every closure of such a function runs compiled code from its next call on. A frame of the function that waits goes on in compiled
//! code once a call returns into it. See [`Handovers`].

use std::collections::HashSet;

use ragwort_common_core::objects::ModuleFields;
use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::vector::{Vector, Vectors};
use ragwort_compiler::WasmCompiler;
use ragwort_compiler::lite::{Chunk, Handovers, LiteCompiler};
use ragwort_compiler::lite::op::Op;
use ragwort_common_core::packed::Packed;

use super::Machine;
use crate::compile::{Access, hosts, load_options, pop_frame, top_frame};
use crate::{
    ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, HOT_CODE, LOADS, LiteCode, LiteCodeFields, OK, WasmClosure, WasmClosureFields, calls, code, report_i32, report_u64,
    set_last_error, with_arena_mut,
};

/// How often the loop must find a function running before the function counts as hot.
const HOT: u32 = 4;

/// The most hot functions that wait for the host. While there are as many, no more are noted, but they can be later.
const WAITING: usize = 32;

/// The most chunks that the host gets at once.
const CHUNKS: usize = 16;

/// The items of a compiled chunk in the vector that `gch_hot_code` returns: its program value, its module, the chunk, and then three for each function: its
/// code, how many slots before the body of the form the table has its first clause, and its [`Handovers`] or `#f`.
const FORM_PROGRAM: usize = 0;
const FORM_MODULE: usize = 1;
const FORM_CHUNK: usize = 2;
const FORM_FUNCTIONS: usize = 3;
const FUNCTION_ITEMS: usize = 3;

impl<'gc> Machine<'_, 'gc> {
    /// Counts `running`, the function that runs while the loop looks at the collector.
    pub(super) fn sample(&mut self, running: Gc<'gc, LiteCode>) {
        let mc = self.mc;
        let Some(body) = running.body(mc).filter(|_| self.stacks.functions.watch) else { return };
        let count = body.heat.get() + 1;
        if count < HOT {
            body.heat.set(count);
        }
        let waiting = mc.root(HOT_CODE);
        if count != HOT || Pairs::new(mc).list_len(waiting).is_none_or(|length| length as usize >= WAITING) {
            return;
        }
        // Without memory for the pair, the next count tries again.
        if let Ok(noted) = Pairs::new(mc).cons(Value::object(mc, running), waiting) {
            mc.set_root(HOT_CODE, noted.value(mc));
            body.heat.set(HOT);
        }
    }
}

/// The chunks to compile next.
struct Chosen<'gc> {
    /// The hot functions, those that these call, and so on, as long as [`Chosen::chunks`] has room for their chunks.
    functions: Vec<Gc<'gc, LiteCode>>,
    seen: HashSet<u64>,
    /// In the order in which the functions led to them.
    chunks: Vec<Chunk<'gc>>,
}

impl<'gc> Chosen<'gc> {
    /// Takes the hot functions off their list, but for those that there is no room for, and finds the chunks that they and the functions that they call are in.
    fn take(mc: &Mutation<'gc>) -> Result<Self, i32> {
        let mut chosen = Chosen { functions: Vec::new(), seen: HashSet::new(), chunks: Vec::new() };
        let mut hot = mc.root(HOT_CODE);
        let mut left = Value::NULL;
        while let Some(pair) = Pair::of(hot) {
            if let Some(code) = pair.head(mc).downcast::<LiteCode>(mc)
                && !chosen.add(mc, code)
            {
                left = Pairs::new(mc).cons(pair.head(mc), left).map_err(crate::code)?.value(mc);
            }
            hot = pair.tail(mc);
        }
        mc.set_root(HOT_CODE, left);
        let mut next = 0;
        while let Some(&caller) = chosen.functions.get(next) {
            chosen.add_callees(mc, caller)?;
            next += 1;
        }
        Ok(chosen)
    }

    /// Adds `code` and its chunk, unless the chunk is compiled already or there is no room for it. Returns `false` if there is no room. Code that runs only once is in
    /// no chunk, but what it calls can be.
    fn add(&mut self, mc: &Mutation<'gc>, code: Gc<'gc, LiteCode>) -> bool {
        if let Some(chunk) = Chunk::of(mc, code)
            && !self.chunks.contains(&chunk)
        {
            if chunk.state(mc) != Value::FALSE {
                return true;
            }
            if self.chunks.len() >= CHUNKS {
                return false;
            }
            self.chunks.push(chunk);
        }
        if self.seen.insert(Value::object(mc, code).to_bits()) {
            self.functions.push(code);
        }
        true
    }

    /// Adds the functions whose closures are in the module variables that `caller` reads or among its constants, which is where imports are, and does the same for the
    /// functions inside it.
    fn add_callees(&mut self, mc: &Mutation<'gc>, caller: Gc<'gc, LiteCode>) -> Result<(), i32> {
        let mut todo = vec![caller];
        while let Some(code) = todo.pop() {
            let (Some(body), Some(module)) = (code.body(mc), code.module(mc)) else { continue };
            let (constants, variables) = (code.items(mc), ModuleFields::items(module, mc));
            mc.spend_work((body.ops.len() + constants.len()) as u64).map_err(crate::code)?;
            for index in 0..constants.len() {
                let constant = constants.get(index);
                todo.extend(constant.downcast::<LiteCode>(mc));
                if let Some(callee) = LiteCompiler::code_of(mc, constant) {
                    self.add(mc, callee);
                }
            }
            for op in body.ops.iter().filter_map(|word| Op::unpack(*word)) {
                if let Op::Load { slot, .. } | Op::LoadChecked { slot, .. } = op
                    && let Some(callee) = LiteCompiler::code_of(mc, variables.get(slot as usize))
                {
                    self.add(mc, callee);
                }
            }
        }
        Ok(())
    }
}

/// Compiles `chunks`, and returns the value for [`install`], or `#f` if there are none. If this fails, all of them can be compiled later, but for those that are too
/// large.
fn compile<'gc>(mc: &Mutation<'gc>, chunks: Vec<Chunk<'gc>>) -> Result<u64, i32> {
    let options = load_options()?;
    let mut forms = Vec::with_capacity(chunks.len());
    let mut compiled = Vec::with_capacity(chunks.len());
    for chunk in chunks {
        let compiler = WasmCompiler::new(&Access, options);
        let made = compiler.compile_running(mc, &chunk.functions(mc), hosts().hosts).and_then(|form| compiler.finish(mc).map(|()| form));
        let form = match made.map_err(crate::compile::compile_error_status) {
            Ok(form) => form,
            Err(status) => {
                compiler.release(mc);
                // A test build does not hide a bug of the compiler.
                if status == ERR_OUT_OF_WORK || (COMPILE_AT_LOAD && status != ERR_OUT_OF_MEMORY) {
                    return Err(status);
                }
                // The chunk is too large, or there is no memory to compile it. It stays in bytecode.
                chunk.set_state(mc, Value::TRUE);
                continue;
            }
        };
        let mut items = vec![form.program, Value::object(mc, form.module), chunk.value(mc)];
        for function in form.functions {
            items.push(Value::object(mc, function.code));
            items.push(Value::fixnum(i64::from(function.before)).ok_or(ERR_INVALID_ARG)?);
            items.push(function.handovers.map_or(Value::FALSE, |handovers| handovers.value(mc)));
        }
        forms.push(Vectors::new(mc).from_slice(&items).map_err(code)?.value(mc));
        compiled.push(chunk);
    }
    if forms.is_empty() {
        return Ok(Value::FALSE.to_bits());
    }
    let hot = Vectors::new(mc).from_slice(&forms).map_err(code)?.value(mc).to_bits();
    for chunk in compiled {
        chunk.set_state(mc, Value::TRUE);
    }
    Ok(hot)
}

/// Whether each load runs its functions as compiled chunks from the start, to test all code that way.
pub(crate) const COMPILE_AT_LOAD: bool = option_env!("RAGWORT_COMPILE_AT_LOAD").is_some() || HAND_OVER;

/// Whether calls run bytecode although each load is compiled, and each frame goes on in compiled code once a call returns into it. This is
/// to test that step at every call.
pub(super) const HAND_OVER: bool = option_env!("RAGWORT_HAND_OVER").is_some();

/// Compiles and installs all chunks of the forms `forms`, closures of bytecode functions that have not run yet.
pub(crate) fn compile_forms(forms: usize) -> Result<(), i32> {
    let hot = calls::released(|mc| {
        let frame = top_frame(mc)?.items(mc);
        let mut chunks = Vec::new();
        for index in forms..frame.len() {
            let Some(form) = LiteCompiler::code_of(mc, frame.get(index)) else { continue };
            let constants = form.items(mc);
            let inner = (0..constants.len()).filter_map(|index| constants.get(index).downcast::<LiteCode>(mc));
            for function in inner.chain([form]) {
                if let Some(chunk) = Chunk::of(mc, function)
                    && chunk.state(mc) == Value::FALSE
                    && !chunks.contains(&chunk)
                {
                    chunks.push(chunk);
                }
            }
        }
        compile(mc, chunks)
    })?;
    if hot == Value::FALSE.to_bits() {
        return Ok(());
    }
    install(hot)
}

/// Has the loop count what runs from now on, for [`hot_code`].
pub(crate) fn watch() -> Result<(), i32> {
    with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
        rt.stacks.functions().watch = true;
        Ok(())
    })
}

/// Compiles the chunks of the functions that run the most, and returns a value for [`install_code`], or `#f` if there are none. Each chunk is returned only once.
/// See the [module's docs](self).
pub fn hot_code() -> u64 {
    let made = crate::begin_run([]).and_then(|[]| {
        calls::released(|mc| {
            let waiting = mc.root(HOT_CODE);
            let made = Chosen::take(mc).and_then(|chosen| compile(mc, chosen.chunks));
            if made.is_err() {
                // Each function is noted only once.
                mc.set_root(HOT_CODE, waiting);
            }
            made
        })
    });
    if let Err(status) = made {
        set_last_error(status);
    }
    report_u64(made)
}

/// Links `hot`, which [`hot_code`] returned, and has the closures of its functions run the compiled code from their next call on.
pub fn install_code(hot: u64) -> i32 {
    let installed = crate::begin_run([hot]).and_then(|[hot]| install(hot));
    report_i32(installed.map(|()| OK))
}

/// Does the work of [`install_code`].
fn install(hot: u64) -> Result<(), i32> {
    // Linking can collect, so a root holds the forms.
    let count = with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
        rt.arena.mutate(|mc| {
            let hot = Vector::of(Value::from_bits(hot)).ok_or(ERR_INVALID_ARG)?;
            let frames = Pairs::new(mc).cons(hot.value(mc), mc.root(LOADS)).map_err(code)?;
            mc.set_root(LOADS, frames.value(mc));
            Ok(hot.items(mc).len())
        })
    })?;
    let installed = (0..count).try_for_each(install_form);
    pop_frame();
    installed
}

/// Installs form number `index` of the vector on top of the root [`LOADS`].
fn install_form(index: usize) -> Result<(), i32> {
    let (program, module) = with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
        rt.arena.mutate(|mc| {
            let form = form(mc, index)?.items(mc);
            Ok((form.get(FORM_PROGRAM).to_bits(), form.get(FORM_MODULE).to_bits()))
        })
    })?;
    // No borrow of the runtime is held here: the exports that the host calls to link borrow it.
    let linked = calls::link(program, module)?;
    with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
        let functions = rt.stacks.functions();
        rt.arena.mutate(|mc| {
            let body = Value::from_bits(linked);
            let slot = body.downcast::<WasmClosure>(mc).ok_or(ERR_INVALID_ARG)?.func_idx(mc);
            let items = form(mc, index)?.items(mc);
            Chunk::from_value(items.get(FORM_CHUNK)).ok_or(ERR_INVALID_ARG)?.set_state(mc, body);
            for at in (FORM_FUNCTIONS..items.len()).step_by(FUNCTION_ITEMS) {
                let replaced = items.get(at).downcast::<LiteCode>(mc).ok_or(ERR_INVALID_ARG)?;
                let before = items.get(at + 1).as_fixnum().and_then(|before| u32::try_from(before).ok()).ok_or(ERR_INVALID_ARG)?;
                if let Some(handovers) = Handovers::from_value(items.get(at + 2)) {
                    handovers.link(mc, slot);
                    replaced.set_handovers(mc, handovers.value(mc));
                }
                if HAND_OVER {
                    continue;
                }
                functions.replace(replaced.body(mc).ok_or(ERR_INVALID_ARG)?, slot.checked_sub(before).ok_or(ERR_INVALID_ARG)?);
            }
            Ok(())
        })
    })
}

fn form<'gc>(mc: &Mutation<'gc>, index: usize) -> Result<Vector<'gc>, i32> {
    Vector::of(top_frame(mc)?.items(mc).get(index)).ok_or(ERR_INVALID_ARG)
}
