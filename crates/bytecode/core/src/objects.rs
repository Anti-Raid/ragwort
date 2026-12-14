//! Garbage-collected object types that only the bytecode back end makes. Their type numbers follow those of
//! [`Common`].

use ragwort_common_types::gc::{Mutation, Segment, Value, objects};
use ragwort_common_core::objects::{Common, KeywordProcedure, Module};

use crate::{Capture, Op};

#[cfg(test)]
#[path = "tests/objects.rs"]
mod tests;

/// Number of cached shape/slot entries per hinted table instruction. See [`Hints`].
pub const HINT_WAYS: usize = 4;
/// Number of slots per hinted table instruction in a [`Hints`] object: one `(shape, position)` pair per way plus the key.
pub const HINT_SLOTS: usize = 2 * HINT_WAYS + 1;
/// Offset within an instruction's [`Hints`] slice storing its constant key.
pub const HINT_KEY: usize = 2 * HINT_WAYS;

objects! {
    /// The objects of the bytecode back end. Another back end numbers its own objects after [`Common`] or after these.
    pub kind Vm after Common;

    /// Compiled procedure bytecode. `ops` is the instruction array ([`Op`]). `constants` is the constant pool table, which is shared across code compiled together. `captures` describes the source of each upvalue of a closure created from the code. `arity` is the encoded parameter arity, which follows Chez Scheme conventions. `module` is an optional reference to the enclosing [`Module`].
    pub struct Bytecode {
        ops: Frozen<std::boxed::Box<[Op]>>,
        constants: Value,
        captures: Frozen<std::boxed::Box<[Capture]>>,
        arity: i64,
        module: Member<Module>,
        /// The procedure's name as a symbol, `#f` for an anonymous procedure, or void for the code of a top-level form.
        name: Value,
        /// Defining `SyntaxSource` value, or `#f` if unknown.
        source: Value,
        /// Byte offset in `source` where the procedure's definition starts.
        start: u32,
        /// [`Sites`] position table for this compilation unit, or `#f` if unavailable.
        sites: Value,
        /// Starting row index and row count in `sites` for this procedure.
        lines_start: u32,
        lines_len: u32,
        /// Inline cache table ([`HINT_SLOTS`] slots per hinted table instruction), or `None` if unused. See [`Hints`].
        hints: Member<Hints>,
        /// Guarded instruction ranges, or `None` if the procedure has no guards.
        guards: Member<GuardTable>,
        /// Dispatch table for `case-lambda` procedures, or `None` for single-clause procedures. See [`ClauseTable`].
        clauses: Member<ClauseTable>,
    }
    /// Non-overlapping guarded instruction ranges for a [`Bytecode`], sorted by start PC. Each instruction maps to its innermost enclosing guard.
    pub struct GuardTable { ranges: Frozen<std::boxed::Box<[crate::GuardRange]>> }
    /// `case-lambda` dispatch table for a [`Bytecode`], tried in declaration order.
    ///
    /// Clause 0 starts at PC 0 and matches the bytecode's top-level `arity`, so fast-path calls enter directly and only mismatched arities consult this table. The frame return link sits past the widest clause's parameters; see [`frame::Linkage::link_slot_of_code`](crate::frame::Linkage::link_slot_of_code).
    ///
    /// An empty `case-lambda` omits this table and sets `arity` to [`Shape::NONE`](ragwort_common_core::arity::Shape::NONE).
    pub struct ClauseTable { clauses: Frozen<crate::Clauses> }
    /// Polymorphic inline cache for hinted table instructions in a [`Bytecode`]. Each instruction owns [`HINT_WAYS`] `(shape, position)` pairs (most recent first):
    ///
    /// - `shape`: cached table shape, or `#f` for an unshaped table.
    /// - `position`: entry index as a fixnum, or `#f` if unused.
    ///
    /// A matching shape guarantees the key lies at `position` (see `Table::get_hinted`), avoiding linear lookup across polymorphic table shapes.
    ///
    /// The trailing slot (`HINT_KEY`) stores the constant key, keeping it out of registers on cache hits. Hints live here rather than in `Bytecode::ops` because instruction arrays are immutable and shared.
    pub struct Hints {} items Value
    /// Source position table for a compilation unit (see [`crate::positions::Table`]). Trailing items hold the sources and procedure names referenced by row index.
    pub struct Sites { table: Frozen<crate::positions::Table> } items Value
    /// A procedure closure: pairs a compiled [`Bytecode`] object with its captured upvalue environment, read by `LoadUpvalue`.
    pub struct Closure { code: Member<Bytecode> } items Value
    /// A slice of stack frames preserved for a continuation, modeled after Chez Scheme continuation records: occupies slots `start..end` within `segment` that are protected from stack overwrites. They end at the boundary where the overlying frame would begin, with `link` specifying the return link where the topmost frame resumes, and `next` referencing the next record down the continuation chain (or `#f`).
    ///
    /// `attachments` contains continuation marks restored upon resumption so that marks created above them disappear upon return. `one_shot` is true when no captured continuation holds the record. A one-shot record can be resumed in place, without copying its frames back onto the stack. This happens in two cases. If the frames are on the stack's current segment, directly below the active frames, the stack takes them back. If `owns` is true, as after a stack overflow, the stack moves back onto the record's segment.
    pub struct Frames {
        segment: Member<Segment>,
        start: u32,
        end: u32,
        link: Value,
        attachments: Value,
        one_shot: bool,
        owns: bool,
        next: Value,
    }
    /// A delimited continuation prompt, represented as a frame in the metacontinuation (modeled after Racket CS). `chain`, `attachments`, and `winders` preserve the outer continuation to which the prompt eventually returns, isolating it from the prompt body. An abort targeting `tag` transfers control to `handler`. Prompts pushed by composable continuations to resume execution at their call site carry no prompt tag (storing void).
    ///
    /// `next` links enclosing prompts innermost-first, terminating in `'()`.
    pub struct Prompt { tag: Value, handler: Value, chain: Value, attachments: Value, winders: Value, next: Value }
    /// A first-class, callable continuation object: encapsulates the continuation record chain (`chain`) and delimited prompts (`prompts`) delimited by an enclosing prompt. `attachments` preserves continuation marks present at capture time (including any tail-position marks from the capturing frame), and `winders` records the dynamic-wind stack. A composable continuation splices on top of the calling continuation; an escape continuation (created by `call/cc` or `call/1cc`) aborts and replaces the current continuation up to the nearest default prompt.
    ///
    /// `kind` is one of `prompts::COMPOSABLE`, `prompts::ESCAPE`, or `prompts::EXIT`. An exit continuation (`call/ec`) stores only its prompt tag in `prompts` and aborts to that prompt when invoked.
    pub struct Continuation { chain: Value, attachments: Value, winders: Value, prompts: Value, kind: u32 }
    /// Represents a `dynamic-wind` guard holding `before` and `after` thunks executed when entering or exiting a dynamic extent. Maintained innermost-first in task and prompt winders lists.
    pub struct Winder { before: Value, after: Value }
    /// A continuation boundary record representing an internal VM control point on the stack chain. When overlying frames return, `kind` specifies the next VM action using operands `a` and `b`. `attachments` and `next` function like those in [`Frames`]. Immutable once constructed, allowing a continuation to resume from it repeatedly.
    pub struct Native { kind: u32, a: Value, b: Value, attachments: Value, next: Value }
    /// A coroutine task: the execution state of one coroutine, allocated in the arena and run by a `ragwort_bytecode_vm::Machine`. `acc` preserves the result accumulator between run steps. `chain` is the chain of continuation records. `attachments` holds the continuation marks as an association list of `(key . value)` pairs. `winders` lists the active [`Winder`]s, and `prompts` lists the enclosing delimited prompts. `spare` and `spare_base` hold a cached stack segment that is reused on stack overflow.
    ///
    /// `body` contains the initial entry procedure before execution begins. While `co/reset` is closing the coroutine, it holds the new body instead. `resumer` points to the task that resumed this one, while `resumed` points to any task currently resumed by it. While suspended, active stack frames reside on `segment` starting at `base` (or are preserved entirely within `chain`). `state_bits` holds the coroutine's state in its low 8 bits: pending, running, dead, failed, or being closed. The bits above hold its position in the idle list. Read them with `Coroutine::state` (in `ragwort-bytecode-state`).
    ///
    /// `values` preserves the multi-value return list between run steps alongside `acc`.
    ///
    /// A task suspended at `co/resume` or `co/yield` is parked: its frames from `base` upward stay on `segment` rather than in `chain`. `park_fp`, `park_pc`, and `park_base` record the resuming frame, PC, and pending call/request register (`park_base == 0` when unparked; `coroutine::TRIED` is set for `co/try-resume`).
    pub struct Task {
        acc: Value,
        chain: Value,
        attachments: Value,
        winders: Value,
        prompts: Value,
        spare: Member<Segment>,
        spare_base: u32,
        body: Value,
        resumer: Value,
        resumed: Value,
        values: Value,
        segment: Member<Segment>,
        base: u32,
        state_bits: u64,
        park_fp: u32,
        park_pc: u32,
        park_base: u32,
    }
    /// A register-spill buffer allocated by `NewSpill` for execution frames that require more local variable storage than the fixed register window provides, accessed via `LoadSpill` and `StoreSpill`.
    pub struct Spill {} items Value
}

impl Hints {
    /// Sentinel position stored by `table-has?` when a shape is known to lack the key; decodes as an
    /// out-of-bounds index via [`Hints::position`].
    #[inline(always)]
    pub fn absent<'gc>() -> Value<'gc> {
        Value::TRUE
    }

    /// Decodes a cached hint position, returning `usize::MAX` for uninitialized or sentinel slots so
    /// lookups miss safely.
    #[inline(always)]
    pub fn position(slot: Value<'_>) -> usize {
        slot.as_fixnum().map_or(usize::MAX, |position| position as usize)
    }
}

/// Tests for procedure objects: `Procedures(mc).is_procedure(value)`.
#[derive(Clone, Copy)]
pub struct Procedures<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Procedures<'_, 'gc> {
    /// Returns whether value `value` is callable as a procedure (a closure, a continuation, or a
    /// keyword procedure).
    #[inline]
    pub fn is_procedure(self, value: Value<'gc>) -> bool {
        let mc = self.0;
        value.downcast::<Closure>(mc).is_some()
            || value.downcast::<Continuation>(mc).is_some()
            || value.downcast::<KeywordProcedure>(mc).is_some()
    }
}

