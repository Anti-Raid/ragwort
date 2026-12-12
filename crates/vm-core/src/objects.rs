//! Garbage-collected object types used by the virtual machine. Type identifiers extend the base types in `ragwort-types`.

use ragwort_types::gc::table::TableHead;
use ragwort_types::gc::{Mutation, Segment, Value, objects};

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
    pub kind Vm;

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
    /// An empty `case-lambda` omits this table and sets `arity` to [`Shape::NONE`](crate::frame::Shape::NONE).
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
    /// A compiled `syntax-case` pattern descriptor along with the literal identifiers and pattern data it references (see [`crate::syntax_case`]).
    pub struct SyntaxPattern { shape: Frozen<std::boxed::Box<crate::syntax_case::PatternShape>> } items Value
    /// A compiled `syntax` template descriptor and its constituent syntax objects used for macro output expansion.
    pub struct SyntaxTemplate { shape: Frozen<std::boxed::Box<crate::syntax_case::TemplateShape>> } items Value
    /// A procedure closure: pairs a compiled [`Bytecode`] object with its captured upvalue environment, read by `LoadUpvalue`.
    pub struct Closure { code: Member<Bytecode> } items Value
    /// A mutable heap cell (indirection box) representing a mutated variable shared across multiple capturing closures.
    pub struct Box { value: Value }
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
    /// A continuation prompt tag used for delimited control. `name` holds the optional name passed to `make-continuation-prompt-tag`, or void.
    pub struct Tag { name: Value }
    /// Language printer constant referenced by interpolated-string bytecode. See [`crate::printer`].
    pub struct Printer { printer: Frozen<&'static crate::printer::PrinterDef> }
    /// A first-class, callable continuation object: encapsulates the continuation record chain (`chain`) and delimited prompts (`prompts`) delimited by an enclosing prompt. `attachments` preserves continuation marks present at capture time (including any tail-position marks from the capturing frame), and `winders` records the dynamic-wind stack. A composable continuation splices on top of the calling continuation; an escape continuation (created by `call/cc` or `call/1cc`) aborts and replaces the current continuation up to the nearest default prompt.
    ///
    /// `kind` is one of `prompts::COMPOSABLE`, `prompts::ESCAPE`, or `prompts::EXIT`. An exit continuation (`call/ec`) stores only its prompt tag in `prompts` and aborts to that prompt when invoked.
    pub struct Continuation { chain: Value, attachments: Value, winders: Value, prompts: Value, kind: u32 }
    /// An exception condition object: `failure` classifies the error type and names the operation that raised it, while `message` and `irritants` hold the error message and detail values passed to `error`. For a fault raised by the VM, `message` is void and `irritants` holds the values the failed operation was given. `trace` is `#f` until the condition is first raised, and then holds the call trace recorded by `ragwort_vm::report`.
    pub struct Condition { failure: Frozen<crate::failure::Failure>, message: Value, irritants: Value, trace: Value }
    /// Represents a `dynamic-wind` guard holding `before` and `after` thunks executed when entering or exiting a dynamic extent. Maintained innermost-first in task and prompt winders lists.
    pub struct Winder { before: Value, after: Value }
    /// A continuation boundary record representing an internal VM control point on the stack chain. When overlying frames return, `kind` specifies the next VM action using operands `a` and `b`. `attachments` and `next` function like those in [`Frames`]. Immutable once constructed, allowing a continuation to resume from it repeatedly.
    pub struct Native { kind: u32, a: Value, b: Value, attachments: Value, next: Value }
    /// A coroutine task: the execution state of one coroutine, allocated in the arena and run by a `ragwort_vm::Machine`. `acc` preserves the result accumulator between run steps. `chain` is the chain of continuation records. `attachments` holds the continuation marks as an association list of `(key . value)` pairs. `winders` lists the active [`Winder`]s, and `prompts` lists the enclosing delimited prompts. `spare` and `spare_base` hold a cached stack segment that is reused on stack overflow.
    ///
    /// `body` contains the initial entry procedure before execution begins. While `co/reset` is closing the coroutine, it holds the new body instead. `resumer` points to the task that resumed this one, while `resumed` points to any task currently resumed by it. While suspended, active stack frames reside on `segment` starting at `base` (or are preserved entirely within `chain`). `state_bits` holds the coroutine's state in its low 8 bits: pending, running, dead, failed, or being closed. The bits above hold its position in the idle list. Read them with `Coroutine::state` (in `ragwort-vm-state`).
    ///
    /// On the root task, `idle` forms a ring of suspended coroutines whose frames remain on their stack segment, or `#f` if none (see `Coroutine::keep_idle`).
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
        idle: Value,
        values: Value,
        segment: Member<Segment>,
        base: u32,
        state_bits: u64,
        park_fp: u32,
        park_pc: u32,
        park_base: u32,
    }
    /// A runtime module instance. Its items are the top-level variable slots, which the slot instructions access. A slot holds `UNDEFINED` until its variable is defined. `names` is an immutable vector of the variable names, used in diagnostic messages. `interface` is an opaque value defined by the compiler. It describes the module's exports to importing modules.
    pub struct Module {
        name: Value,
        names: Value,
        interface: Frozen<std::boxed::Box<dyn std::any::Any>>,
    } items Value
    /// A procedure accepting keyword arguments (see `ragwort_vm::keyword`): wraps a `core` procedure and an optional `plain` procedure, accompanied by sorted lists of accepted `keywords` and `required` keywords.
    pub struct KeywordProcedure { plain: Value, core: Value, keywords: Value, required: Value }
    /// Descriptor for a record structure type (see [`crate::structs`]):
    ///
    /// - `name`: The structure type name (symbol).
    /// - `names`: An immutable vector of field name symbols, ordered supertype fields first.
    /// - `field_flags`: An immutable bytevector containing per-field [`FieldFlags`](crate::structs::FieldFlags) bits.
    /// - `fields`: Total number of fields across this type and its ancestors.
    /// - `flags`: Encoded [`TypeFlags`](crate::structs::TypeFlags) bitfield.
    /// - `variants`: For an enum type, an immutable vector of variant types in declaration order; for a variant type, its fixnum index in that vector; `#f` otherwise.
    /// - `owner`: Declaring module token, or `#f`. Code in that module passes the same token to `dot-ref` to access private fields (see [`crate::structs::Structs::field_named`]).
    /// - Trailing items store the ancestor supertypes, ordered outermost first.
    /// - `checks`: `#f`, or a vector with the predicate of each field that this type declares with one, at the field's index. See [`crate::structs::Structs::field_check`].
    /// - `builtin`: The id of the builtin struct that the type is, or is a subtype of. Zero for any other type. See [`crate::structs::BuiltinStruct`].
    pub struct StructType { name: Value, names: Value, field_flags: Value, fields: u32, flags: u32, variants: Value, owner: Value, checks: Value, meta: Value, builtin: u64 } items Value
    /// An instance of a record structure type: `kind` references its defining [`StructType`] descriptor, and trailing items store its field values.
    pub struct Struct { kind: Member<StructType> } items Value
    /// A register-spill buffer allocated by `NewSpill` for execution frames that require more local variable storage than the fixed register window provides, accessed via `LoadSpill` and `StoreSpill`.
    pub struct Spill {} items Value
    /// Weak reference (see `make-weak`). Heap objects are stored weakly in `target` with tag [`HELD`]; immediate values cannot die and are stored directly in `value` with an empty `target`.
    pub struct WeakRef { target: Tagged, value: Value }
    /// Ephemeron table (see `make-ephemeron-table`): a GC-managed identity table whose entries are ephemerons.
    pub struct EphemeronTable { table: Member<TableHead> }
    /// Growable UTF-8 string builder (see `make-string-builder`). Trailing items pack 8 UTF-8 bytes per `u64` (matching flat strings). `written` tracks committed bytes; writes only occur at or after `written`.
    pub struct StringBuilder { written: u64 } items u64
    /// Mutable string buffer (see `make-string-buffer`) pairing a [`StringBuilder`] with its active byte length (`bytes`) and character count (`chars`).
    pub struct StringBuffer { builder: Member<StringBuilder>, bytes: u64, chars: u64 }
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

/// Tag on a [`WeakRef`]'s `target` indicating it originally referenced a heap object. Retained after the object is collected.
pub const HELD: u32 = 1;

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

