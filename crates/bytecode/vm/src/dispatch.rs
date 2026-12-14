//! Dispatch with one handler per instruction, for the `become` feature (nightly Rust).
//!
//! Each instruction kind has its own fast-path handler, an instance of [`Table::quick`], which falls back to [`Table::handle`]. A handler runs its instruction and then tail-calls the
//! handler of the next one, so every handler ends with its own indirect jump. The program counter and the instruction slice
//! stay in argument registers between instructions. [`Run::go`] with a `match` loop has one shared jump, and keeps them in
//! memory.
//!
//! A handler first tries [`Step::quick`], which has no calls. A handler whose code makes a call saves registers on entry, even
//! when it takes no call, so the rest of the instruction is in a second handler that the first one tail-calls.
//!
//! Instructions other than plain ones go through [`Run::control`], as in the `match` loop. They store the program counter first.

use std::convert::Infallible;

use super::{Exit, Run};
use crate::step::Step;
use crate::{Control, Fault, Op};

/// A handler: runs `op`, which is at `pc - 1` in `ops`, and the instructions after it.
///
/// `table` is [`TABLE`]. As an argument it stays in a register, so a jump needs no load of its address.
type Handler = for<'r, 's, 'gc> fn(&'r mut Run<'s, 'gc>, &'gc [Op], usize, &'gc Op, &'static Table) -> Result<Infallible, Exit<'gc>>;

/// The handler of each instruction kind, by [`Op::ordinal`]. A struct, as a type alias can't refer to itself through [`Handler`].
pub(super) struct Table([Handler; HANDLERS]);

/// The number of handlers. It is fixed so the table can be written out, and must not be less than the number of instruction
/// kinds.
const HANDLERS: usize = 128;
const _: () = assert!(Op::VARIANTS <= HANDLERS);

/// Writes out the table of handlers, one for each ordinal.
macro_rules! handlers {
    ($($ordinal:literal)*) => {
        Table([$(Table::quick::<$ordinal>),*])
    };
}

static TABLE: Table = handlers!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66 67 68 69 70 71 72 73 74 75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 113 114 115 116 117 118 119 120 121 122 123 124 125 126 127);

/// Runs the instruction at `pc` in `ops`: jumps to its handler.
macro_rules! next {
    ($run:ident, $ops:ident, $pc:expr, $table:ident) => {{
        let pc: usize = $pc;
        let Some(op) = $ops.get(pc) else {
            $run.pc = pc;
            return Err(Fault::Malformed.into());
        };
        become $table.0[op.ordinal() % HANDLERS]($run, $ops, pc + 1, op, $table)
    }};
}

impl Table {
    /// Runs the instructions from the program counter of `run`.
    pub(super) fn start<'s, 'gc>(run: &mut Run<'s, 'gc>) -> Result<Infallible, Exit<'gc>> {
        let (ops, pc) = (run.cx.ops, run.pc);
        Self::begin(run, ops, pc, &Op::ReturnReceived, &TABLE)
    }

    /// Starts the handlers at `pc`. It has a handler's signature, so it can tail-call one.
    fn begin<'s, 'gc>(run: &mut Run<'s, 'gc>, ops: &'gc [Op], pc: usize, _op: &'gc Op, table: &'static Table) -> Result<Infallible, Exit<'gc>> {
        next!(run, ops, pc, table)
    }

    /// The handler of the instruction kind whose ordinal is `ORDINAL`: runs [`Step::quick`], or else [`Self::handle`].
    ///
    /// Testing the ordinal first lets the compiler keep only the code of that kind.
    fn quick<'s, 'gc, const ORDINAL: usize>(run: &mut Run<'s, 'gc>, ops: &'gc [Op], pc: usize, op: &'gc Op, table: &'static Table) -> Result<Infallible, Exit<'gc>> {
        let mut next = pc;
        if op.ordinal() == ORDINAL && op.quick(&mut run.cx, &mut next) {
            next!(run, ops, next, table)
        }
        become Self::handle::<ORDINAL>(run, ops, pc, op, table)
    }

    /// Runs the instruction whose ordinal is `ORDINAL` with the shared [`Step::step`] code.
    // Inlined into `quick`, it would make `quick` save registers.
    #[inline(never)]
    fn handle<'s, 'gc, const ORDINAL: usize>(run: &mut Run<'s, 'gc>, ops: &'gc [Op], pc: usize, op: &'gc Op, table: &'static Table) -> Result<Infallible, Exit<'gc>> {
        let op = *op;
        if op.ordinal() != ORDINAL {
            run.pc = pc;
            return Err(Fault::Malformed.into());
        }
        let mut pc = pc;
        let control = match op.step(&mut run.cx, &mut pc) {
            Ok(Control::Next) => next!(run, ops, pc, table),
            Ok(control) => control,
            Err(fault) => {
                run.pc = pc;
                return Err(fault.into());
            }
        };
        run.pc = pc;
        run.control(control)?;
        let (ops, pc) = (run.cx.ops, run.pc);
        next!(run, ops, pc, table)
    }
}
