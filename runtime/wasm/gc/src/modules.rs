//! Modules: the variables of compiled code. A program's item `PROGRAM_MODULE` is a [`Module`] object, whose items are the
//! module's variables, as on the VM. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.

use ragwort_common_core::objects::{Module, ModuleFields};
use ragwort_common_types::gc::Value;
use ragwort_common_types::vector::{AnyVector, Vectors};
use ragwort_wasm_compiler::codegen::ProgramValue;
use ragwort_wasm_layout::{PROGRAM_CODE_HEADER, PROGRAM_CODE_INIT, PROGRAM_CODE_LINK, PROGRAM_CODE_NONE, PROGRAM_CODE_ROOT, PROGRAM_CODE_TABLE_SIZE, PROGRAM_CONSTANTS};

use crate::{ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERR_OUT_OF_BOUNDS, ERR_TYPE, OK, Runtime, SMALL, code, report_i32, room, with_arena_mut, with_mutation_i32, with_mutation_u64};

/// Makes a module named `name` (a symbol, or anything for none) whose variables are the items of the vector `items`.
/// Spends a unit of work per variable.
pub fn make_module(name: u64, items: u64) -> u64 {
    with_mutation_u64(|mc| {
        let items = AnyVector::of(Value::from_bits(items)).ok_or(ERR_TYPE)?;
        let len = items.len(mc);
        room(mc, len.saturating_mul(16) + 4 * SMALL)?;
        mc.spend_work(len as u64).map_err(code)?;
        let names = Vectors::new(mc).immutable_from_slice(&vec![Value::FALSE; len]).map_err(code)?.value(mc);
        let interface: Box<dyn std::any::Any> = Box::new(());
        let module = Module::new(mc, Value::from_bits(name), names, mc.frozen(interface).map_err(code)?, len, Value::UNDEFINED).map_err(code)?;
        let variables = module.items(mc);
        for index in 0..len {
            variables.set(mc, index, items.get(mc, index).unwrap_or(Value::UNDEFINED));
        }
        Ok(Value::object(mc, module))
    })
}

/// Makes the program vector of the program value `program`, code that a compile in this runtime made, for the module `module`:
/// the module, then the values of the constants as they are. Fails with `ERR_TYPE` if `program` is no program value or `module`
/// no module, and with `ERR_OUT_OF_BOUNDS` if the code uses more variables than the module has. Spends a unit of work per
/// constant.
pub fn program(program: u64, module: u64) -> u64 {
    with_mutation_u64(|mc| {
        let program = ProgramValue::of(mc, Value::from_bits(program)).ok_or(ERR_TYPE)?;
        let module = Value::from_bits(module);
        let variables = module.downcast::<Module>(mc).ok_or(ERR_TYPE)?.items(mc).len();
        if program.slots as usize > variables {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let count = program.values.len(mc);
        room(mc, count.saturating_mul(8) + 2 * SMALL)?;
        mc.spend_work(count as u64).map_err(code)?;
        let mut items = Vec::with_capacity(PROGRAM_CONSTANTS as usize + count);
        items.push(module);
        items.extend((0..count).map(|index| program.values.get(mc, index).unwrap_or(Value::VOID)));
        Ok(Vectors::new(mc).from_slice(&items).map_err(code)?.value(mc))
    })
}

/// Copies the code of the program value `program` to the scratch buffer, after a header of `PROGRAM_CODE_HEADER` bytes: the
/// table size of its module, its root, its `init` export and the link number of its module (`PROGRAM_CODE_NONE` for `init`
/// and for a module that is not linked yet). A linked module's code is not copied. Returns the count of bytes written. Fails
/// with `ERR_INVALID_ARG` if the module of a shared code cell is not finished. Spends a unit of work per byte. See
/// `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20.
pub fn program_code(program: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, scratch, .. } = rt;
        let copied = arena.mutate(|mc| {
            let program = ProgramValue::of(mc, Value::from_bits(program)).ok_or(ERR_TYPE)?;
            let table_size = program.module_table_size(mc).ok_or(ERR_INVALID_ARG)?;
            let link = program.link(mc);
            let bytes = if link.is_some() {
                None
            } else {
                Some(program.bytes(mc).ok_or(ERR_INVALID_ARG)?)
            };
            let len = bytes.map_or(0, |bytes| bytes.len(mc));
            mc.spend_work(len as u64).map_err(code)?;
            let header = PROGRAM_CODE_HEADER as usize;
            let total = header + len;
            if scratch.len() < total {
                scratch.resize(total, 0);
            }
            let words = [
                (PROGRAM_CODE_TABLE_SIZE, table_size),
                (PROGRAM_CODE_ROOT, program.root),
                (PROGRAM_CODE_INIT, program.init.unwrap_or(PROGRAM_CODE_NONE)),
                (PROGRAM_CODE_LINK, link.unwrap_or(PROGRAM_CODE_NONE)),
            ];
            for (offset, word) in words {
                let offset = offset as usize;
                scratch[offset..offset + 4].copy_from_slice(&word.to_le_bytes());
            }
            if let Some(bytes) = bytes {
                scratch[header..total].copy_from_slice(&bytes.bytes(mc, 0, len));
            }
            i32::try_from(total).map_err(|_| ERR_OUT_OF_BOUNDS)
        });
        report_i32(copied)
    })
}

/// Records `link`, the number that the host gave the module of the program value `program` when it linked it, in the
/// program's code cell, so the host links the module once for all of its forms. A program with a module of its own records
/// nothing. Fails with `ERR_TYPE` if `program` is no program value, and with `ERR_OUT_OF_BOUNDS` if `link` is
/// `PROGRAM_CODE_NONE`. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20.
pub fn program_linked(program: u64, link: u32) -> i32 {
    with_mutation_i32(|mc| {
        let program = ProgramValue::of(mc, Value::from_bits(program)).ok_or(ERR_TYPE)?;
        if link == PROGRAM_CODE_NONE {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        program.set_link(mc, link);
        Ok(OK)
    })
}
