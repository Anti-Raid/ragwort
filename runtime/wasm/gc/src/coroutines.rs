//! Coroutine stacks for compiled code.
//!
//! Each coroutine runs on its own arena [`Segment`], and the main program runs on one more. One [`Stack`] moves between
//! them, as in the VM, so the collector, lingering segments and idle compaction work the same way. Compiled code reaches
//! the current segment through the [`Window`], at the fixed address that [`stack_window`] returns.
//!
//! # What compiled code promises
//!
//! - A continuation call writes a record of the caller's live values at `sp` and raises `sp` past it (see `docs/wasm-abi/coroutines-records-and-calls.md`, section
//!   4.15). A native call writes no memory. Since a call that allocates may collect (see `docs/wasm-abi/collection-and-fuel.md`, section 4.2), a frame also stores the
//!   values it still needs below `sp` before each call that may allocate.
//! - The collector reads every slot below `sp` as a value. A word written to a segment is a value, or is even so that it
//!   reads as a fixnum. A stale word below `sp` is safe: it was traced at the last collection or written since.
//! - A record header stores its parent as a byte offset from `base`, never as an address, because the segment can move
//!   between runs.
//! - No object moves while compiled code runs. Addresses held in Wasm locals stay valid until it returns to the host, as long as
//!   the objects they point to are alive.
//!   Before `gch_maybe_collect`, every Wasm function has returned and `sp` is current. After it, compiled code reads the window
//!   again.
//!
//! # Switching
//!
//! [`resume`] moves to a coroutine's segment. The resumer's own records stay where they are, below the `sp` it left.
//! [`suspend`] and [`finish`] move back to the resumer. Each saves how much of the segment it used and its top record, so
//! the window shows the right `sp` and `frame` after a switch, and returns that record's offset for compiled code to return
//! into.
//!
//! A switch only points the window at another segment. The [`Stack`] stays on the segment it was on, and the runtime
//! notes each coroutine that it entered. Before a collection, the runtime moves the stack through every noted
//! segment and ends on the running one, as the VM would have at each switch. So the collector sees each segment's frames
//! and their write barriers, and the bookkeeping is paid once per segment and collection instead of at every switch.

use std::cell::Cell;

use ragwort_common_types::gc::raw::Raw;
use ragwort_common_types::gc::{Arena, Gc, Mutation, OutOfMemory, ScratchVec, Segment, Stack, Value, slot};
use ragwort_common_types::pair::{Pair, Pairs};

use ragwort_common_core::Fault;
use ragwort_common_core::kind::Kind;
use ragwort_wasm_layout::{KINDS, START_RECORD_SLOTS};

use crate::marks::Marks;
use crate::{
    CORO_CLOSING, CORO_DEAD, CORO_FAILED, CORO_NEW, CORO_RUNNING, CORO_SUSPENDED, ERR_INVALID_ARG, ERR_OUT_OF_BOUNDS, ERR_TYPE, OK, Runtime, SMALL,
    WasmCoroutine, WasmCoroutineFields, code, room, set_last_error, with_arena_mut, with_mutation_u64,
};

#[cfg(test)]
#[path = "tests/coroutines.rs"]
mod tests;

#[path = "records.rs"]
pub mod records;

#[path = "lite/mod.rs"]
pub(crate) mod lite;

/// Slots of the main program's segment.
pub(crate) const MAIN_SLOTS: usize = 2048;

/// Free slots of the segment that a program goes on in after a continuation took over the one it was on.
const FRESH_SLOTS: usize = 512;

/// Slots of a coroutine's segment when its maker asks for none.
const DEFAULT_SLOTS: u32 = 32;

/// Fewest slots of a coroutine's segment.
const MIN_SLOTS: u32 = 8;

/// Bytes of one slot.
const SLOT: usize = 8;

/// The low half of a size word: the shifted slot count.
const LOW_HALF: u64 = u32::MAX as u64;

/// Where compiled code finds the current segment. In wasm32 it is four `u32`s: `base` at 0, `end` at 4, `sp` at 8 and
/// `frame` at 12, then the `u64` values `marks` at 16 and `winders` at 24, the `u64` number `count` at 32, the `u64` value
/// `value` at 40, the `u64` number `pause_at` at 48, and the `u32` `delimiter` at 56.
///
/// The runtime keeps the three values in root slots from one settle to the next, so compiled code writes them with no
/// barrier.
#[repr(C)]
pub struct Window {
    /// Address of the segment's first slot.
    base: Cell<usize>,
    /// Address past the segment's last slot. A frame that would pass it asks for [`grow`] first.
    end: Cell<usize>,
    /// Address of the first free slot.
    sp: Cell<usize>,
    /// Byte offset from `base` of the top continuation record. Compiled code moves it at every continuation call and
    /// return, and a switch saves and restores it.
    frame: Cell<usize>,
    /// The running program's continuation marks: a chain of `WasmMark`s, innermost first, or the empty list.
    marks: Cell<u64>,
    /// The running program's winders: a chain of `WasmWinder`s, innermost first, or the empty list.
    winders: Cell<u64>,
    /// How many values go with a returned `VALUES`. They are in the top slots below `sp`, the last one on top.
    count: Cell<u64>,
    /// The value that a control call leaves for compiled code to return into the record whose offset it returns.
    value: Cell<u64>,
    /// Compiled code pauses at a charge that would leave less work than this. See [`set_pause`].
    pause_at: Cell<u64>,
    /// Byte offset from `base` of the running program's delimiter: the nearest record at or below the top that is not a call.
    /// Each delimiter record but a start record, which is at the bottom, holds the offset of the one below it.
    delimiter: Cell<usize>,
    /// Address of the list of the native variants. See [`lite::Functions::natives`].
    natives: Cell<usize>,
}

// The offsets that the host and compiled code read the window by. Only wasm32 has them: `usize` is wider elsewhere.
#[cfg(target_arch = "wasm32")]
const _: () = {
    assert!(std::mem::offset_of!(Window, base) == ragwort_wasm_layout::WINDOW_BASE as usize);
    assert!(std::mem::offset_of!(Window, end) == ragwort_wasm_layout::WINDOW_END as usize);
    assert!(std::mem::offset_of!(Window, sp) == ragwort_wasm_layout::WINDOW_SP as usize);
    assert!(std::mem::offset_of!(Window, frame) == ragwort_wasm_layout::WINDOW_FRAME as usize);
    assert!(std::mem::offset_of!(Window, marks) == ragwort_wasm_layout::WINDOW_MARKS as usize);
    assert!(std::mem::offset_of!(Window, winders) == ragwort_wasm_layout::WINDOW_WINDERS as usize);
    assert!(std::mem::offset_of!(Window, count) == ragwort_wasm_layout::WINDOW_COUNT as usize);
    assert!(std::mem::offset_of!(Window, value) == ragwort_wasm_layout::WINDOW_VALUE as usize);
    assert!(std::mem::offset_of!(Window, pause_at) == ragwort_wasm_layout::WINDOW_PAUSE_AT as usize);
    assert!(std::mem::offset_of!(Window, delimiter) == ragwort_wasm_layout::WINDOW_DELIMITER as usize);
    assert!(std::mem::offset_of!(Window, natives) == ragwort_wasm_layout::WINDOW_NATIVES as usize);
    assert!(size_of::<Window>() == ragwort_wasm_layout::WINDOW_BYTES as usize);
};

impl Window {
    fn new() -> Self {
        let empty = Value::NULL.to_bits();
        Self {
            base: Cell::new(0),
            end: Cell::new(0),
            sp: Cell::new(0),
            frame: Cell::new(0),
            marks: Cell::new(empty),
            winders: Cell::new(empty),
            count: Cell::new(0),
            value: Cell::new(Value::VOID.to_bits()),
            pause_at: Cell::new(0),
            delimiter: Cell::new(0),
            natives: Cell::new(0),
        }
    }
}

/// The arena's own root slots, which [`Stacks`] keeps its values in from one settle to the next.
#[derive(Clone, Copy)]
enum Root {
    /// The main program's segment.
    Main,
    /// The running coroutine, `#f` for the main program.
    Current,
    /// The window's `marks`.
    Marks,
    /// The main program's marks while a coroutine runs.
    MainMarks,
    /// The window's `winders`.
    Winders,
    /// The main program's winders while a coroutine runs.
    MainWinders,
    /// The window's `value`.
    Value,
    /// The main program's coroutine handle returned by `gcc_running`, `#f` until requested.
    MainCoro,
    /// The calls that led to the last raise. See [`records::take_trace`].
    RaiseTrace,
}

/// The number of the arena's own root slots.
pub(crate) const STACK_ROOTS: usize = Root::RaiseTrace as usize + 1;

/// The marks, the winders and the delimiter of a program while it is away.
#[derive(Clone, Copy)]
struct Registers {
    marks: u64,
    winders: u64,
    delimiter: usize,
}

/// What a coroutine or the main program keeps while it is away.
#[derive(Clone, Copy)]
pub(crate) struct Away<'gc> {
    pub(crate) segment: Gc<'gc, Segment>,
    /// The slots of the segment in use.
    pub(crate) top: usize,
    /// The byte offset of the top record.
    pub(crate) frame: usize,
    registers: Registers,
}

/// The runtime's stack, the window onto it, and what the main program keeps while a coroutine runs.
///
/// It holds values as bits between calls. Nothing moves while code runs, and [`Stacks::refresh`] reads them again from
/// their roots after each collection.
pub(crate) struct Stacks {
    /// On the segment that the last settle left it on.
    stack: Stack,
    /// Boxed so that its address stays the same while the runtime moves.
    window: Box<Window>,
    /// The running coroutine, `#f` for the main program. Its root slot is written when the stacks settle.
    current: u64,
    /// The main program's segment, also in its root slot.
    main: u64,
    /// Slots that the main program used when it last resumed a coroutine.
    main_top: usize,
    /// The main program's top record while a coroutine runs.
    main_frame: usize,
    /// The main program's continuation marks while a coroutine runs, also in their root slot.
    main_marks: u64,
    /// The main program's winders while a coroutine runs, also in their root slot.
    main_winders: u64,
    /// The main program's delimiter while a coroutine runs.
    main_delimiter: usize,
    /// Counts the settles. A coroutine entered since the last one has this in its `seen` field.
    epoch: u64,
    /// True if the main program's segment was entered since the last settle.
    main_seen: bool,
    /// Coroutines entered since the last settle.
    seen: Vec<u64>,
    /// The segments that continuations took over since the last settle, with the slots that they use. See [`Stacks::hand_over`]. Also
    /// those of coroutines that ended, with 0. See [`Stacks::drop_segment`].
    handed: Vec<(u64, usize)>,
    /// The program that last left its segment to a continuation, and the slots that it used. When it grows its stack again, the
    /// segment gets that size at once, which saves the copies of growing step by step. A collection keeps this only for the running
    /// program.
    regrow: (u64, usize),
    /// The coroutine, or `#f` for the main program, whose segment the last settle left the stack on.
    on: u64,
    /// Coroutine handle representing the main program for `(co/running)`, lazily allocated.
    main_coro: u64,
    /// The calls that led to the last raise, as [`WasmJump`] holds them, until [`records::take_trace`] takes them.
    raise_trace: u64,
    /// The coroutine that cannot yield, because the host runs code on its stack from inside a call, or `#f`. See [`pin_running`].
    pinned: u64,
    /// The bytecode functions, by their slots of the function table.
    functions: lite::Functions,
}

/// The values that [`Stacks::take_values`] took: `count` slots of the segment with the slots `words`, from slot `first`.
struct Taken<'gc> {
    words: &'gc [Cell<u64>],
    first: usize,
    count: usize,
}

impl Stacks {
    /// Starts on a new main segment, using the arena's first [`STACK_ROOTS`] root slots.
    pub(crate) fn new(mc: &Mutation<'_>) -> Result<Self, OutOfMemory> {
        let segment = Segment::new(mc, MAIN_SLOTS)?;
        let main = Value::object(mc, segment);
        mc.set_root(Root::Main as usize, main);
        mc.set_root(Root::Current as usize, Value::FALSE);
        let stack = mc.stack(segment)?;
        stack.set_top_after_unseen_writes(0);
        let stacks = Self {
            stack,
            window: Box::new(Window::new()),
            current: Value::FALSE.to_bits(),
            main: main.to_bits(),
            main_top: 0,
            main_frame: 0,
            main_marks: Value::NULL.to_bits(),
            main_winders: Value::NULL.to_bits(),
            main_delimiter: 0,
            epoch: 1,
            main_seen: true,
            seen: Vec::new(),
            handed: Vec::new(),
            regrow: (0, 0),
            on: Value::FALSE.to_bits(),
            main_coro: Value::FALSE.to_bits(),
            raise_trace: Value::FALSE.to_bits(),
            pinned: Value::FALSE.to_bits(),
            functions: lite::Functions::default(),
        };
        stacks.show(mc, segment, 0);
        stacks.keep_registers(mc);
        Ok(stacks)
    }

    /// Returns the slots below `sp`. Fails with [`ERR_OUT_OF_BOUNDS`] if `sp` is outside the segment or between two slots.
    pub(crate) fn used(&self) -> Result<usize, i32> {
        let window = &*self.window;
        let used = window.sp.get().checked_sub(window.base.get()).ok_or(ERR_OUT_OF_BOUNDS)?;
        if !used.is_multiple_of(SLOT) || window.sp.get() > window.end.get() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        Ok(used / SLOT)
    }

    /// Returns the slots of the running segment, also those above `sp`.
    #[inline]
    #[allow(unsafe_code)]
    pub(crate) fn words<'gc>(&self, mc: &Mutation<'gc>) -> &'gc [Cell<u64>] {
        let base = self.window.base.get();
        let len = (self.window.end.get() - base) / SLOT;
        debug_assert!(
            self.place(mc, Value::from_bits(self.current))
                .is_some_and(|(segment, _)| std::ptr::eq(segment.item_slots::<slot::u64>(mc).words(), std::ptr::slice_from_raw_parts(base as *const Cell<u64>, len))),
            "the window shows another segment than the running one"
        );
        // SAFETY: only `show` sets `base` and `end`, to the first slot of the running segment and past its last one. The slots are in
        // the arena's memory, which stays for `'gc`, and no segment moves during a mutation. Any bits are a `u64`, and `Cell` allows the
        // other references to them.
        unsafe { std::slice::from_raw_parts(base as *const Cell<u64>, len) }
    }

    /// Returns the slots of the running segment and the first of its top `count` slots below `sp`, which hold the arguments of a call.
    /// Fails with [`ERR_OUT_OF_BOUNDS`] if fewer slots are in use.
    pub(crate) fn arguments<'gc>(&self, mc: &Mutation<'gc>, count: usize) -> Result<(&'gc [Cell<u64>], usize), i32> {
        let first = self.used()?.checked_sub(count).ok_or(ERR_OUT_OF_BOUNDS)?;
        Ok((self.words(mc), first))
    }

    /// Copies the top `count` slots below `sp` to `words`, and returns the copies, or `None` if `words` is too short for them. Fails
    /// with [`ERR_OUT_OF_BOUNDS`] if fewer slots are in use.
    pub(crate) fn copy_top<'a>(&self, arena: &Arena, count: usize, words: &'a mut [u64]) -> Result<Option<&'a [u64]>, i32> {
        if count > self.used()? {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let Some(words) = words.get_mut(..count) else { return Ok(None) };
        arena.mutate(|mc| {
            let (running, first) = self.arguments(mc, count)?;
            let slots = running.get(first..first + count).ok_or(ERR_OUT_OF_BOUNDS)?;
            for (word, slot) in words.iter_mut().zip(slots) {
                *word = slot.get();
            }
            Ok(Some(&*words))
        })
    }

    /// Pushes `words` onto the running stack, and returns the slot of the first one. Grows the segment if it has no room.
    fn push_words(&mut self, mc: &Mutation<'_>, words: &[u64]) -> Result<i32, i32> {
        let first = self.used()?;
        let end = first.checked_add(words.len()).ok_or(ERR_OUT_OF_BOUNDS)?;
        let slots = self.words_up_to(mc, end)?.get(first..end).ok_or(ERR_OUT_OF_BOUNDS)?;
        for (slot, word) in slots.iter().zip(words) {
            slot.set(*word);
        }
        self.window.sp.set(self.window.base.get() + end * SLOT);
        i32::try_from(first).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    pub(crate) fn functions(&mut self) -> &mut lite::Functions {
        &mut self.functions
    }

    /// Makes calls through the slots of `body` run it.
    pub(crate) fn publish(&mut self, body: &ragwort_wasm_layout::lite::LiteBody) {
        self.functions.publish(body);
        self.window.natives.set(self.functions.natives());
    }

    /// Makes room in the list of native variants for the first `slots` slots of the function table. The budget of `arena` pays for it.
    pub(crate) fn reserve_natives(&mut self, arena: &Arena, slots: u32) -> Result<(), OutOfMemory> {
        self.functions.reserve_natives(arena, slots as usize)?;
        self.window.natives.set(self.functions.natives());
        Ok(())
    }

    /// Notes the native variants of a compiled form that has the `len` table slots from `start` up: for each of `variants`, the slot of a function and that of
    /// its variant. [`Stacks::reserve_natives`] comes first.
    pub(crate) fn add_natives(&mut self, start: u32, len: u32, variants: &[(u32, u32)]) {
        self.functions.add_natives(start, len, variants);
    }

    /// Puts the first `used` slots of the running segment in use.
    fn set_used(&self, used: usize) {
        self.window.sp.set(self.window.base.get() + used * SLOT);
    }

    /// Lowers `sp` by `count` slots, which the caller checked are in use. The collector voids the slots above `sp`.
    pub(crate) fn pop(&self, count: usize) {
        let window = &*self.window;
        window.sp.set(window.sp.get() - count * SLOT);
    }

    /// Takes the values that `value` stands for off the running stack: with `VALUES`, the window's `count` slots on top of it.
    /// Until something else is pushed or a collection runs, they stay readable in the segment for [`Stacks::put_taken`].
    fn take_values<'gc>(&self, mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Option<Taken<'gc>>, i32> {
        // With no values there is nothing to move, and the window's `count` stays 0.
        if value != Value::VALUES || self.window.count.get() == 0 {
            return Ok(None);
        }
        let count = usize::try_from(self.window.count.get()).map_err(|_| ERR_OUT_OF_BOUNDS)?;
        let (words, first) = self.arguments(mc, count)?;
        self.pop(count);
        Ok(Some(Taken { words, first, count }))
    }

    /// Pushes the values that `taken` took onto the running stack, the one that the switch `moved` to. See [`Stacks::put`]. If the
    /// switch did not happen, they are dropped.
    fn put_taken<'gc>(&mut self, mc: &Mutation<'gc>, taken: Option<Taken<'gc>>, moved: Result<i32, i32>) -> Result<(), i32> {
        if let Some(taken) = taken
            && moved.is_ok()
        {
            return self.copy_taken(mc, taken.words, taken.first, taken.count);
        }
        Ok(())
    }

    /// Pushes `count` slots of `words` from slot `first` onto the running stack. It is out of line so that a switch with one
    /// value, the common one, stays small.
    #[inline(never)]
    fn copy_taken<'gc>(&mut self, mc: &Mutation<'gc>, words: &'gc [Cell<u64>], first: usize, count: usize) -> Result<(), i32> {
        let slots = words.get(first..first + count).ok_or(ERR_OUT_OF_BOUNDS)?;
        self.put(mc, count, slots.iter().map(|slot| Value::from_bits(slot.get())))
    }

    /// Pushes the items of the proper list `list` onto the running stack. See [`Stacks::put`].
    fn put_list<'gc>(&mut self, mc: &Mutation<'gc>, list: Value<'gc>) -> Result<(), i32> {
        let count = Pairs::new(mc).list_len(list).ok_or(ERR_TYPE)?;
        self.put(mc, usize::try_from(count).map_err(|_| ERR_OUT_OF_BOUNDS)?, Pairs::new(mc).elements(list))
    }

    /// Pushes the `count` values of `values` onto the running stack, where they go with a returned `VALUES`. Grows the segment if
    /// it has no room, and charges a unit of work for each value.
    pub(crate) fn put<'gc>(&mut self, mc: &Mutation<'gc>, count: usize, values: impl Iterator<Item = Value<'gc>>) -> Result<(), i32> {
        mc.spend_work(count as u64).map_err(code)?;
        let used = self.used()?;
        let end = used.checked_add(count).ok_or(ERR_OUT_OF_BOUNDS)?;
        let slots = self.words_up_to(mc, end)?.get(used..end).ok_or(ERR_OUT_OF_BOUNDS)?;
        for (slot, value) in slots.iter().zip(values) {
            slot.set(value.to_bits());
        }
        self.window.sp.set(self.window.base.get() + end * SLOT);
        self.window.count.set(count as u64);
        Ok(())
    }

    /// Lowers `sp` to slot `first` and leaves room for `head` slots there. The values from slot `from` up to the old `sp` go after them.
    /// Returns the segment's words and how many values those are. The caller fills the room before anything else can run. Grows the segment if it is full, and charges a
    /// unit of work for each value.
    pub(crate) fn make_head<'gc>(&mut self, mc: &Mutation<'gc>, first: usize, from: usize, head: usize) -> Result<(&'gc [Cell<u64>], usize), i32> {
        let used = self.used()?;
        let count = used.checked_sub(from).ok_or(ERR_OUT_OF_BOUNDS)?;
        mc.spend_work(count as u64).map_err(code)?;
        let end = first + head + count;
        let words = self.words_up_to(mc, end)?;
        let to = words.get(first + head..end).ok_or(ERR_OUT_OF_BOUNDS)?;
        let values = words.get(from..used).ok_or(ERR_OUT_OF_BOUNDS)?;
        // The values move up, so the last one goes first.
        for (to, value) in to.iter().zip(values).rev() {
            to.set(value.get());
        }
        self.window.sp.set(self.window.base.get() + end * SLOT);
        self.window.count.set(count as u64);
        Ok((words, count))
    }

    /// Returns the word of slot `index` of the running stack.
    pub(crate) fn word_at(&self, mc: &Mutation<'_>, index: usize) -> Result<u64, i32> {
        let (words, used) = self.arguments(mc, 0)?;
        let words = words.get(..used).ok_or(ERR_OUT_OF_BOUNDS)?;
        words.get(index).map(Cell::get).ok_or(ERR_OUT_OF_BOUNDS)
    }

    /// Returns the slots above `sp` that hold the values of a run that ended with `VALUES`.
    fn left_values<'gc>(&self, mc: &Mutation<'gc>) -> Result<&'gc [Cell<u64>], i32> {
        let count = usize::try_from(self.window.count.get()).map_err(|_| ERR_OUT_OF_BOUNDS)?;
        let (words, first) = self.arguments(mc, 0)?;
        let end = first.checked_add(count).ok_or(ERR_OUT_OF_BOUNDS)?;
        words.get(first..end).ok_or(ERR_OUT_OF_BOUNDS)
    }

    /// Returns the values that go with a returned `VALUES` as a list, and leaves them on the stack. Charges a unit of work for each.
    fn listed_values<'gc>(&self, mc: &Mutation<'gc>) -> Result<Value<'gc>, i32> {
        let count = usize::try_from(self.window.count.get()).map_err(|_| ERR_OUT_OF_BOUNDS)?;
        let (words, first) = self.arguments(mc, count)?;
        mc.spend_work(count as u64).map_err(code)?;
        let slots = words.get(first..first + count).ok_or(ERR_OUT_OF_BOUNDS)?;
        Pairs::new(mc).list_with_tail(slots.iter().map(|slot| Value::from_bits(slot.get())), Value::NULL).map_err(code)
    }

    /// Points the window at `segment`, whose live frames end at slot `top`.
    fn show<'gc>(&self, mc: &Mutation<'gc>, segment: Gc<'gc, Segment>, top: usize) {
        // Only the address is taken. Compiled code writes the slots under the rules in the module docs.
        let slots = segment.item_slots::<slot::u64>(mc).words();
        let base = slots.as_ptr() as usize;
        self.window.base.set(base);
        self.window.end.set(base + slots.len() * SLOT);
        self.window.sp.set(base + top * SLOT);
    }

    /// Returns the segment of `owner`, a coroutine or `#f` for the main program, and the slots it used when it left.
    fn place<'gc>(&self, mc: &Mutation<'gc>, owner: Value<'gc>) -> Option<(Gc<'gc, Segment>, usize)> {
        match owner.downcast::<WasmCoroutine>(mc) {
            Some(made) => Some((made.segment(mc).downcast::<Segment>(mc)?, made.top(mc) as usize)),
            None => Some((Value::from_bits(self.main).downcast::<Segment>(mc)?, self.main_top)),
        }
    }

    /// Saves `top` as the slots that `owner`, a coroutine or `#f` for the main program, uses while it is away.
    fn save_top<'gc>(&mut self, mc: &Mutation<'gc>, owner: Value<'gc>, top: usize) {
        // A top is at most a segment's length, which fits.
        let top = u32::try_from(top).unwrap_or(u32::MAX);
        match owner.downcast::<WasmCoroutine>(mc) {
            Some(made) => made.set_top(mc, top),
            None => self.main_top = top as usize,
        }
    }

    /// Returns what `owner`, a coroutine or `#f` for the main program, keeps while it is away, or `None` for a coroutine that has ended.
    #[inline]
    pub(crate) fn away<'gc>(&self, mc: &Mutation<'gc>, owner: Value<'gc>) -> Option<Away<'gc>> {
        let Some(made) = owner.downcast::<WasmCoroutine>(mc) else {
            return Some(Away {
                segment: Value::from_bits(self.main).downcast::<Segment>(mc)?,
                top: self.main_top,
                frame: self.main_frame,
                registers: Registers { marks: self.main_marks, winders: self.main_winders, delimiter: self.main_delimiter },
            });
        };
        Some(Away {
            segment: made.segment(mc).downcast::<Segment>(mc)?,
            top: made.top(mc) as usize,
            frame: made.frame(mc) as usize,
            registers: Registers {
                marks: made.marks(mc).to_bits(),
                winders: made.winders(mc).to_bits(),
                delimiter: made.delimiter(mc) as usize,
            },
        })
    }

    /// Saves what the running program `owner`, a coroutine or `#f` for the main program, keeps while it is away: `top` slots in use, the
    /// top record `frame`, and the window's marks, winders and delimiter.
    #[inline(always)]
    fn save<'gc>(&mut self, mc: &Mutation<'gc>, owner: Value<'gc>, top: usize, frame: usize) {
        let window = &*self.window;
        let (marks, winders, delimiter) = (window.marks.get(), window.winders.get(), window.delimiter.get());
        let Some(made) = owner.downcast::<WasmCoroutine>(mc) else {
            self.main_top = top;
            self.main_frame = frame;
            self.main_marks = marks;
            self.main_winders = winders;
            self.main_delimiter = delimiter;
            return;
        };
        // The slots and the byte offsets of a segment fit.
        made.set_top(mc, u32::try_from(top).unwrap_or(u32::MAX));
        made.set_frame(mc, u32::try_from(frame).unwrap_or(u32::MAX));
        made.set_delimiter(mc, u32::try_from(delimiter).unwrap_or(u32::MAX));
        // These two seldom change, and a write of an object has a barrier.
        if made.marks(mc).to_bits() != marks {
            made.set_marks(mc, Value::from_bits(marks));
        }
        if made.winders(mc).to_bits() != winders {
            made.set_winders(mc, Value::from_bits(winders));
        }
    }

    /// Makes `owner`, a coroutine or `#f` for the main program, the running program, from what it kept. What ran before has been saved.
    #[inline]
    fn go_on<'gc>(&mut self, mc: &Mutation<'gc>, owner: Value<'gc>, away: Away<'gc>) {
        self.current = owner.to_bits();
        self.enter(mc, owner);
        self.show(mc, away.segment, away.top);
        self.window.frame.set(away.frame);
        self.window.marks.set(away.registers.marks);
        self.window.winders.set(away.registers.winders);
        self.window.delimiter.set(away.registers.delimiter);
    }

    /// Notes that compiled code may write the segment of `owner` before the next settle.
    fn enter<'gc>(&mut self, mc: &Mutation<'gc>, owner: Value<'gc>) {
        match owner.downcast::<WasmCoroutine>(mc) {
            Some(made) => {
                if made.seen(mc) != self.epoch {
                    made.set_seen(mc, self.epoch);
                    self.seen.push(owner.to_bits());
                }
            }
            None => self.main_seen = true,
        }
    }

    /// Moves the stack through every segment entered since the last settle and ends on the running one, so the
    /// collector can run. A bad `sp` keeps the running coroutine's last top, and its error is returned.
    pub(crate) fn settle(&mut self, mc: &Mutation<'_>) -> Result<(), i32> {
        let current = Value::from_bits(self.current);
        let measured = self.used();
        if let Ok(top) = measured {
            self.save_top(mc, current, top);
        }
        // Compiled code may have written frames on the stack's segment since the last settle. A switch away retires the
        // segment and clears the slots above its top, so the top must be current first.
        if let Some((segment, top)) = self.place(mc, Value::from_bits(self.on))
            && segment == self.stack.segment(mc)
        {
            self.stack.set_top_after_unseen_writes(top);
        }
        if self.regrow.0 != self.current {
            self.regrow = (0, 0);
        }
        for (segment, top) in std::mem::take(&mut self.handed) {
            let Some(segment) = Value::from_bits(segment).downcast::<Segment>(mc) else { continue };
            if segment != self.stack.segment(mc) {
                self.stack.switch(mc, segment);
            }
            self.stack.set_top_after_unseen_writes(top);
        }
        for index in 0..self.seen.len() {
            let owner = Value::from_bits(self.seen[index]);
            if let Some((segment, top)) = self.place(mc, owner) {
                self.stack.switch(mc, segment);
                self.stack.set_top_after_unseen_writes(top);
            }
        }
        self.seen.clear();
        if self.main_seen {
            if let Some((segment, top)) = self.place(mc, Value::FALSE) {
                self.stack.switch(mc, segment);
                self.stack.set_top_after_unseen_writes(top);
            }
            self.main_seen = false;
        }
        if let Some((segment, top)) = self.place(mc, current) {
            self.stack.switch(mc, segment);
            self.stack.set_top_after_unseen_writes(top);
        }
        mc.set_root(Root::Current as usize, current);
        self.keep_registers(mc);
        // The records of an open run are above an entry record, so its top record is never at offset 0.
        mc.hold_code(current != Value::FALSE || self.window.frame.get() != 0);
        self.on = current.to_bits();
        self.epoch += 1;
        // The running program goes on writing its segment.
        self.enter(mc, current);
        measured.map(|_| ())
    }

    /// Writes the window's values and the main program's saved ones to their root slots, so a collection keeps them.
    fn keep_registers(&self, mc: &Mutation<'_>) {
        let window = &*self.window;
        mc.set_root(Root::Marks as usize, Value::from_bits(window.marks.get()));
        mc.set_root(Root::Winders as usize, Value::from_bits(window.winders.get()));
        mc.set_root(Root::Value as usize, Value::from_bits(window.value.get()));
        mc.set_root(Root::MainMarks as usize, Value::from_bits(self.main_marks));
        mc.set_root(Root::MainWinders as usize, Value::from_bits(self.main_winders));
        mc.set_root(Root::MainCoro as usize, Value::from_bits(self.main_coro));
        mc.set_root(Root::RaiseTrace as usize, Value::from_bits(self.raise_trace));
    }

    /// Reads the values held as bits again after a collection, which may have moved them, and points the window at the
    /// running segment.
    pub(crate) fn refresh(&mut self, mc: &Mutation<'_>) {
        self.current = mc.root(Root::Current as usize).to_bits();
        self.main = mc.root(Root::Main as usize).to_bits();
        let window = &*self.window;
        window.marks.set(mc.root(Root::Marks as usize).to_bits());
        window.winders.set(mc.root(Root::Winders as usize).to_bits());
        window.value.set(mc.root(Root::Value as usize).to_bits());
        self.main_marks = mc.root(Root::MainMarks as usize).to_bits();
        self.main_winders = mc.root(Root::MainWinders as usize).to_bits();
        self.main_coro = mc.root(Root::MainCoro as usize).to_bits();
        self.raise_trace = mc.root(Root::RaiseTrace as usize).to_bits();
        self.on = self.current;
        self.regrow.0 = self.current;
        let segment = self.stack.segment(mc);
        self.show(mc, segment, self.stack.top());
    }
}

impl Runtime {
    /// Settles the stacks before a collection. See [`Stacks::settle`].
    fn grow_stack(&mut self, slots: usize) -> Result<i32, i32> {
        let Runtime { arena, stacks, .. } = self;
        arena.mutate(|mc| stacks.grow(mc, slots))
    }

    /// Pushes `words` onto the running stack, and returns the slot of the first one. Never collects.
    pub(crate) fn push_words(&mut self, words: &[u64]) -> Result<i32, i32> {
        let Runtime { arena, stacks, .. } = self;
        arena.mutate(|mc| stacks.push_words(mc, words))
    }

    pub(crate) fn settle_stacks(&mut self) -> Result<(), i32> {
        let Runtime { arena, stacks, .. } = self;
        arena.mutate(|mc| stacks.settle(mc))
    }

    /// Forgets the guards of the forms that collections dropped, and frees the cells of their table reads.
    pub(crate) fn forget_dead_forms(&mut self) {
        for form in self.arena.take_dead_forms() {
            records::forget_guards(form.start, form.len);
            self.free_cells(form.cells);
        }
    }

    /// Frees the hint cells at `address`, if there are any.
    pub(crate) fn free_cells(&self, address: u32) {
        self.arena.refund_kept(crate::hints::free_cells(address));
    }

    /// Points the window at the segment again after a collection, which may have moved it, and returns `status`. A bad
    /// `sp` before the collection, from [`Stacks::settle`], is returned as the error.
    pub(crate) fn collected(&mut self, settled: Result<(), i32>, status: i32) -> i32 {
        let Runtime { arena, stacks, .. } = self;
        arena.mutate(|mc| stacks.refresh(mc));
        crate::note_collection();
        crate::hints::saw_changes(arena.hint_changes());
        self.forget_dead_forms();
        match settled {
            Ok(()) => status,
            Err(error) => {
                set_last_error(error);
                -error
            }
        }
    }
}

/// Pushes `bits` at `sp` of the running segment, as compiled code does, growing it when full. Returns the slot, or a negative
/// status. Tests use it in place of compiled code.
#[cfg(test)]
pub(crate) fn push(bits: u64) -> i32 {
    let full = with_arena_mut(true, |rt| rt.stacks.window.sp.get() + SLOT > rt.stacks.window.end.get());
    if full {
        // Growing may collect. The value is in no slot yet, so the call keeps it as an export keeps its arguments.
        crate::start_call();
        crate::hold_argument(bits);
        let grown = grow(1);
        if grown < 0 {
            return grown;
        }
    }
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let Ok(top) = stacks.used() else { return -ERR_OUT_OF_BOUNDS };
        let stored = arena.mutate(|mc| {
            stacks.words(mc).get(top).ok_or(ERR_OUT_OF_BOUNDS)?.set(bits);
            Ok::<(), i32>(())
        });
        if let Err(status) = stored {
            return -status;
        }
        stacks.window.sp.set(stacks.window.sp.get() + SLOT);
        top as i32
    })
}

/// Reads slot `index` of the running segment.
#[cfg(test)]
pub(crate) fn slot(index: usize) -> u64 {
    with_arena_mut(crate::ERROR_SENTINEL, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        arena.mutate(|mc| {
            stacks.words(mc).get(index).map_or(crate::ERROR_SENTINEL, Cell::get)
        })
    })
}

/// Returns the first of the values that a run left as `value`, or `#<void>` if there is none. With `VALUES` they are the slots above
/// `sp`.
pub(crate) fn first_returned(value: u64) -> Result<u64, i32> {
    if value != Value::VALUES.to_bits() {
        return Ok(value);
    }
    with_arena_mut(Err(crate::ERR_NOT_INITIALIZED), |rt| {
        let Runtime { arena, stacks, .. } = rt;
        arena.mutate(|mc| Ok(stacks.left_values(mc)?.first().map_or(Value::VOID.to_bits(), Cell::get)))
    })
}

/// Returns the first of the top `count` slots of the running stack.
pub(crate) fn first_of(count: usize) -> Result<usize, i32> {
    with_arena_mut(Err(crate::ERR_NOT_INITIALIZED), |rt| rt.stacks.used()?.checked_sub(count).ok_or(ERR_OUT_OF_BOUNDS))
}

/// Cuts the running stack to slot `first`, if it is longer.
pub(crate) fn cut_to_slot(first: usize) {
    with_arena_mut((), |rt| {
        if rt.stacks.used().is_ok_and(|used| used > first) {
            rt.stacks.window.sp.set(rt.stacks.window.base.get() + first * SLOT);
        }
    });
}

/// Pushes `procedure` and the items of the list `args`. Returns the slot of the procedure. Fails with `ERR_TYPE` if `args` is no proper
/// list.
pub(crate) fn push_call(procedure: u64, args: u64) -> Result<usize, i32> {
    with_arena_mut(Err(crate::ERR_NOT_INITIALIZED), |rt| {
        let Runtime { arena, stacks, .. } = rt;
        arena.mutate(|mc| {
            let first = stacks.used()?;
            let (pairs, args) = (Pairs::new(mc), Value::from_bits(args));
            let count = pairs.list_len(args).and_then(|count| usize::try_from(count).ok()).ok_or(ERR_TYPE)?;
            stacks.put(mc, count + 1, std::iter::once(Value::from_bits(procedure)).chain(pairs.elements(args)))?;
            Ok(first)
        })
    })
}

/// What [`crate::calls::run_in_coroutine`] does with its coroutine.
pub(crate) enum Renewed {
    /// It is the main one, so the procedure runs on the running stack.
    Main,
    /// It is new, with the procedure as its body.
    Ready,
    /// Its finalizers run first: see [`crate::calls::run_close`].
    Closes,
}

/// Makes `co` ready to run the procedure in slot `first`. Returns the procedure too. Fails with `ERR_TYPE` if one of them is of another
/// type, and with [`ERR_BUSY`](crate::ERR_BUSY) if `co` runs or is suspended.
pub(crate) fn renew(co: u64, first: usize) -> Result<(Renewed, u64), i32> {
    with_arena_mut(Err(crate::ERR_NOT_INITIALIZED), |rt| {
        let Runtime { arena, stacks, .. } = rt;
        arena.mutate(|mc| {
            let procedure = Value::from_bits(stacks.word_at(mc, first)?);
            let made = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
            if Kind::of_in(procedure, &KINDS) != Kind::Procedure {
                return Err(ERR_TYPE);
            }
            let renewed = if co == stacks.main_coro {
                if crate::calls::running() {
                    return Err(crate::ERR_BUSY);
                }
                Renewed::Main
            } else {
                let state = made.state(mc);
                if !matches!(state, CORO_NEW | CORO_DEAD | CORO_FAILED) {
                    return Err(crate::ERR_BUSY);
                }
                if made.finalizers(mc) != Value::NULL {
                    Renewed::Closes
                } else if state == CORO_NEW {
                    // Its body is written to its segment when it first runs.
                    made.set_proc(mc, procedure);
                    made.set_marks(mc, Marks::NONE.value());
                    Renewed::Ready
                } else {
                    stacks.reset_coroutine_body(mc, made, procedure, Marks::NONE)?;
                    Renewed::Ready
                }
            };
            Ok((renewed, procedure.to_bits()))
        })
    })
}

/// Checks the coroutine that [`crate::calls::resume_coroutine_error`] gets.
pub(crate) fn check_coroutine(co: u64) -> Result<(), i32> {
    with_arena_mut(Err(crate::ERR_NOT_INITIALIZED), |rt| {
        rt.arena.mutate(|mc| Value::from_bits(co).downcast::<WasmCoroutine>(mc).map(|_| ()).ok_or(ERR_TYPE))
    })
}

/// Checks the arguments of [`crate::calls::run_close`].
pub(crate) fn check_close(co: u64, renew: u64) -> Result<(), i32> {
    with_arena_mut(Err(crate::ERR_NOT_INITIALIZED), |rt| {
        rt.arena.mutate(|mc| {
            let renew = Value::from_bits(renew);
            let co = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
            let runs = matches!(co.state(mc), CORO_RUNNING | CORO_CLOSING);
            if runs || (renew != Value::FALSE && Kind::of_in(renew, &KINDS) != Kind::Procedure) {
                return Err(ERR_TYPE);
            }
            Ok(())
        })
    })
}

/// Lowers `sp` of the running segment by `count` slots.
#[cfg(test)]
pub(crate) fn pop(count: usize) {
    with_arena_mut((), |rt| rt.stacks.pop(count));
}

/// Returns the slots in use below `sp` of the running segment. Tests use it to check that calls pop their arguments.
#[cfg(test)]
pub(crate) fn depth() -> usize {
    with_arena_mut(0, |rt| rt.stacks.used().unwrap_or(usize::MAX))
}

/// The most units of work that compiled code does between two pauses. The collector can only do its work at a pause.
const SLICE: u64 = 1 << 26;

/// Makes compiled code pause after at most [`SLICE`] more units of work.
pub(crate) fn start_slice() -> Result<(), i32> {
    let left = crate::work_left();
    with_arena_mut(Err(crate::ERR_NOT_INITIALIZED), |rt| {
        rt.stacks.window.pause_at.set(left.saturating_sub(SLICE));
        Ok(())
    })
}

/// Does the collector's work that is due while compiled code is paused, and starts its next slice. Fails with
/// [`ERR_OUT_OF_WORK`](crate::ERR_OUT_OF_WORK) if the code paused because its work is spent.
pub(crate) fn end_pause() -> Result<(), i32> {
    // Without a later pause point, only a request of `Stacks::pause_now` pauses code that has work left. The window has the pause point of the
    // innermost run, and all runs share the work, so a run may go on with one that a run inside it set.
    if with_arena_mut(0, |rt| rt.stacks.window.pause_at.get()) == 0 {
        return Err(crate::ERR_OUT_OF_WORK);
    }
    // The last export that the code called recorded arguments that no longer matter.
    crate::start_call();
    let status = crate::maybe_collect();
    if status < 0 {
        return Err(-status);
    }
    start_slice()
}

/// Returns the value that a run raised or yielded.
pub(crate) fn window_value() -> u64 {
    with_arena_mut(crate::ERROR_SENTINEL, |rt| rt.stacks.window.value.get())
}

impl Stacks {
    /// Makes compiled code pause at its next charge, so that a collection that is due runs there.
    pub(crate) fn pause_now(&self) {
        self.window.pause_at.set(ragwort_wasm_layout::PAUSE_NOW);
    }

    /// Drops a request of [`Stacks::pause_now`] once the collector's work is done, so that a host that sets no new pause does not pause at
    /// every charge after it.
    pub(crate) fn forget_pause_now(&self) {
        if self.window.pause_at.get() == ragwort_wasm_layout::PAUSE_NOW {
            self.window.pause_at.set(0);
        }
    }
}

/// Returns the address of the [`Window`] (`0` if uninitialized). It stays the same until `gch_init` or `gch_reset`.
pub fn stack_window() -> u32 {
    // `base` is the window's first field, so its address is the window's.
    with_arena_mut(0, |rt| rt.stacks.window.base.as_ptr() as usize as u32)
}

/// Makes a new coroutine whose body is `entry`, on a segment of `slots` slots (a default when `0`). It starts with the inherited marks
/// of the running program.
///
/// The segment starts with a start record that returns into the support module's start function: the first return into
/// the coroutine calls it with the resume value, and it calls the body. See
/// `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
pub fn make_coroutine(entry: u64, slots: u32) -> u64 {
    let marks = with_arena_mut(Value::NULL.to_bits(), |rt| rt.stacks.window.marks.get());
    new_coroutine(entry, slots, marks)
}

/// Makes a new coroutine as [`make_coroutine`] does, which catches the tags in the list `tags`.
pub fn make_tagged_coroutine(entry: u64, tags: u64) -> u64 {
    let marks = with_arena_mut(Value::NULL.to_bits(), |rt| rt.stacks.window.marks.get());
    with_mutation_u64(|mc| {
        let tags = Value::from_bits(tags);
        if Pairs::new(mc).list_len(tags).is_none() {
            return Err(ERR_TYPE);
        }
        let marks = Marks::from_bits(marks).inherited(mc)?;
        room(mc, DEFAULT_SLOTS as usize * SLOT + SMALL)?;
        Stacks::coroutine(mc, Value::from_bits(entry), DEFAULT_SLOTS, marks, tags)
    })
}

/// Does the work of [`make_coroutine`]. The coroutine starts with those of `marks` that are inherited.
pub(crate) fn new_coroutine(entry: u64, slots: u32, marks: u64) -> u64 {
    with_mutation_u64(|mc| {
        let marks = Marks::from_bits(marks).inherited(mc)?;
        let slots = if slots == 0 {
            DEFAULT_SLOTS
        } else {
            slots.max(MIN_SLOTS)
        };
        room(mc, slots as usize * SLOT + SMALL)?;
        Stacks::coroutine(mc, Value::from_bits(entry), slots, marks, Value::NULL)
    })
}

/// The switch that a switch export makes.
#[derive(Clone, Copy)]
enum Switch {
    /// To a coroutine, from its resumer.
    Resume(u64),
    /// Back to the resumer, leaving the coroutine dead.
    Finish,
}

impl Runtime {
    /// Makes `switch`, delivering `value`, and reports the record to return into.
    fn switch(&mut self, switch: Switch, value: u64) -> i32 {
        let Runtime { arena, stacks, .. } = self;
        let result = arena.mutate(|mc| {
            stacks.switch(mc, switch, Value::from_bits(value))
        });
        report(result)
    }
}

impl Stacks {
    /// Makes `switch`, delivering `value`. Returns the record to return into.
    fn switch<'gc>(&mut self, mc: &Mutation<'gc>, switch: Switch, value: Value<'gc>) -> Result<i32, i32> {
        let taken = self.take_values(mc, value)?;
        let (moved, refused) = match switch {
            Switch::Resume(co) => (self.resume(mc, Value::from_bits(co)), Fault::NotPending),
            Switch::Finish => (self.leave(mc, CORO_DEAD), Fault::NoCoroutine),
        };
        self.put_taken(mc, taken, moved)?;
        self.switched(mc, moved, value, refused)
    }
}

/// Unpacks the last of `count` slots below `Window.sp` as a proper Scheme list onto the running segment, growing the
/// segment if needed, and returns the new total slot count. On a failure it pops the `count` slots, so `sp` is where it was
/// before they were pushed, and returns a negative value with the failure in the last-error word: `-1`, the refused fault, with
/// `REFUSED = Fault::ImproperList`, if the last slot is not a proper list, or the status of a fatal error.
pub fn stack_spread(count: u32) -> i32 {
    spread(count, None)
}

/// Unpacks the last of `count` slots as [`stack_spread`] does, for a call of host function `host`. If the function does not take
/// that many arguments, the failure is `-1` too, with `REFUSED = Fault::Arity`.
pub fn host_spread(host: u32, count: u32) -> i32 {
    spread(count, Some(host))
}

fn spread(count: u32, host: Option<u32>) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let count = count as usize;
            if count == 0 {
                return Err(ERR_OUT_OF_BOUNDS);
            }
            let (words, base) = stacks.arguments(mc, count)?;
            let tail_val = Value::from_bits(
                words
                    .get(base + count - 1)
                    .ok_or(ERR_OUT_OF_BOUNDS)?
                    .get(),
            );
            let mut items = ScratchVec::new(mc);
            let mut at = tail_val;
            while let Some(cell) = Pair::of(at) {
                mc.spend_work(1).map_err(code)?;
                items.push(cell.head(mc)).map_err(code)?;
                at = cell.tail(mc);
            }
            if at != Value::NULL {
                records::set_refused(Fault::ImproperList);
                return Err(REFUSED_SPREAD);
            }
            let leading = count - 1;
            let total = leading.checked_add(items.len()).ok_or(ERR_OUT_OF_BOUNDS)?;
            if let Some(host) = host {
                let number = u16::try_from(host).map_err(|_| ERR_OUT_OF_BOUNDS)?;
                let declared = crate::compile::hosts().def(number).ok_or(ERR_OUT_OF_BOUNDS)?;
                if !declared.arity.takes(total) {
                    let words = words.get(base..base + leading).ok_or(ERR_OUT_OF_BOUNDS)?;
                    let mut before = Vec::with_capacity(leading);
                    for word in words {
                        before.push(word.get());
                    }
                    records::refuse_host_call(number, before, tail_val.to_bits());
                    return Err(REFUSED_SPREAD);
                }
            }
            let needed_end = base.checked_add(total).ok_or(ERR_OUT_OF_BOUNDS)?;
            let used = stacks.used()?;
            if needed_end > words.len() {
                let extra = needed_end.saturating_sub(used);
                stacks.grow(mc, extra)?;
            }
            let words = stacks.words(mc);
            for (offset, item) in items.iter().enumerate() {
                words.get(base + leading + offset).ok_or(ERR_OUT_OF_BOUNDS)?.set(item.to_bits());
            }
            stacks.window.sp.set(stacks.window.base.get() + needed_end * SLOT);
            i32::try_from(total).map_err(|_| ERR_OUT_OF_BOUNDS)
        });
        // A failure leaves `sp` past the pushed slots, in the segment that the window shows even when it grew, so popping them
        // puts `sp` back where the caller found it.
        if result.is_err()
            && let Ok(used) = stacks.used()
            && used >= count as usize
        {
            stacks.pop(count as usize);
        }
        match result {
            Err(REFUSED_SPREAD) => {
                set_last_error(REFUSED_SPREAD);
                REFUSED_SPREAD
            }
            other => report(other),
        }
    })
}

/// The status that [`stack_spread`] and [`host_spread`] give for a call that cannot happen: the refused fault's code for
/// `gcc_raise_fault`, which raises the fault in `REFUSED`.
const REFUSED_SPREAD: i32 = -1;

/// Moves to coroutine `co`, which is new or suspended, and returns the byte offset of its top record, which compiled code
/// returns `value` into. The value is also at the window's `value`. A coroutine that is running or dead raises
/// `not-pending`, and a value that is not one raises `wrong-type`: then the record is a guard's. See `docs/wasm-abi/coroutines-records-and-calls.md`, section
/// 4.15.
pub fn resume(co: u64, value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| rt.switch(Switch::Resume(co), value))
}

/// Leaves the current coroutine suspended, with its top record at the window's `frame`, and moves back to its resumer.
/// Returns the byte offset of the resumer's top record, which compiled code returns `value` into. The main program has
/// nothing to leave and raises `no-coroutine`.
pub fn suspend(value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            stacks.suspend(mc, Value::from_bits(value))
        });
        report(result)
    })
}

/// Keeps the running coroutine from yielding until [`pin`] gets the result, which is the coroutine that this kept from it before. The
/// host is about to run code on the running stack from inside a call, and that call must end first.
///
/// One coroutine at a time is enough: code that runs on another one meanwhile cannot get back to a coroutine that was pinned before.
pub(crate) fn pin_running() -> u64 {
    with_arena_mut(Value::FALSE.to_bits(), |rt| std::mem::replace(&mut rt.stacks.pinned, rt.stacks.current))
}

/// Keeps the coroutine `pinned` from yielding, or none with `#f`.
pub(crate) fn pin(pinned: u64) {
    with_arena_mut((), |rt| rt.stacks.pinned = pinned);
}

/// Marks the current coroutine dead, because its body returned `value`, and moves back to its resumer. Returns the byte
/// offset of the resumer's top record, which compiled code returns `value` into.
pub fn finish(value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        if rt.has_finalizers() {
            return rt.finish_finalized(value);
        }
        rt.switch(Switch::Finish, value)
    })
}

/// Moves the current frames to a segment with at least `slots` more free slots, so a frame that would pass `end` fits.
/// Offsets stay valid, and addresses held in Wasm locals do not.
///
/// It never collects, so values that the caller holds only in Wasm locals stay alive. It may draw on the collector's
/// reserve; the next call that allocates asks for a collection.
pub fn grow(slots: u32) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let result = rt.grow_stack(slots as usize);
        report(result)
    })
}

/// Returns the running coroutine object for `(co/running)`: the innermost running coroutine without tags, or a persistent `CORO_RUNNING`
/// coroutine representing the main program.
pub fn running() -> u64 {
    with_arena_mut(crate::ERROR_SENTINEL, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        match arena.mutate(|mc| stacks.untagged(mc).map(Value::to_bits)) {
            Ok(running) if running != Value::FALSE.to_bits() => {
                set_last_error(OK);
                running
            }
            Ok(_) => rt.main_coroutine(),
            Err(status) => {
                set_last_error(status);
                crate::ERROR_SENTINEL
            }
        }
    })
}

/// Returns the persistent `CORO_RUNNING` coroutine that stands for the main program, also while a coroutine runs.
pub fn main_coroutine() -> u64 {
    with_arena_mut(crate::ERROR_SENTINEL, Runtime::main_coroutine)
}

/// Records `result` as the last error and returns it as a status.
fn report(result: Result<i32, i32>) -> i32 {
    let status = match result {
        Ok(status) => status,
        Err(error) => -error,
    };
    let error = if status < 0 {
        -status
    } else {
        OK
    };
    set_last_error(error);
    status
}

impl Runtime {
    /// Does the work of [`main_coroutine`].
    fn main_coroutine(&mut self) -> u64 {
        if self.stacks.main_coro != Value::FALSE.to_bits() {
            set_last_error(OK);
            return self.stacks.main_coro;
        }
        if self.arena.mutate(|mc| room(mc, SMALL)) == Err(crate::ERR_NEEDS_COLLECTION)
            && let Err(status) = self.collect_for_call()
        {
            set_last_error(status);
            return crate::ERROR_SENTINEL;
        }
        let Runtime { arena, stacks, .. } = self;
        let result = arena.mutate(|mc| stacks.make_main_coroutine(mc).map(Value::to_bits));
        crate::note_allocated(SMALL);
        self.pause_if_due();
        match result {
            Ok(bits) => {
                set_last_error(OK);
                bits
            }
            Err(error) => {
                set_last_error(error);
                crate::ERROR_SENTINEL
            }
        }
    }
}

impl Stacks {
    /// Makes a new coroutine whose body is `entry`, on a segment of `slots` slots, with the marks `marks`. It catches the tags in the list
    /// `tags`.
    fn coroutine<'gc>(mc: &Mutation<'gc>, entry: Value<'gc>, slots: u32, marks: Marks<'gc>, tags: Value<'gc>) -> Result<Value<'gc>, i32> {
        let segment = Self::start_segment(mc, slots)?;
        let made = WasmCoroutine::new(
            mc,
            entry,
            Value::object(mc, segment),
            Value::FALSE,
            Value::NULL,
            START_RECORD_SLOTS,
            0,
            CORO_NEW,
            0,
            marks.value(),
            0,
            Value::FALSE,
            Value::NULL,
            tags,
            Value::NULL,
        )
        .map_err(code)?;
        Ok(Value::object(mc, made))
    }

    /// Makes the coroutine that stands for the main program, and keeps it.
    fn make_main_coroutine<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<Value<'gc>, i32> {
        let made = WasmCoroutine::new(
            mc,
            Value::FALSE,
            Value::from_bits(self.main),
            Value::FALSE,
            Value::NULL,
            0,
            0,
            CORO_RUNNING,
            0,
            Value::NULL,
            0,
            Value::FALSE,
            Value::NULL,
            Value::NULL,
            Value::NULL,
        )
        .map_err(code)?;
        let value = Value::object(mc, made);
        self.main_coro = value.to_bits();
        mc.set_root(Root::MainCoro as usize, value);
        Ok(value)
    }

    /// Resumes `co`, a coroutine or a resumption.
    fn resume<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>) -> Result<i32, i32> {
        match co.downcast::<WasmCoroutine>(mc) {
            Some(made) => self.enter_coroutine(mc, made, CORO_RUNNING),
            None => self.use_resumption(mc, co),
        }
    }

    fn enter_coroutine<'gc>(&mut self, mc: &Mutation<'gc>, made: Gc<'gc, WasmCoroutine>, next_state: u32) -> Result<i32, i32> {
        let state = made.state(mc);
        if state != CORO_NEW && state != CORO_SUSPENDED {
            return Err(ERR_INVALID_ARG);
        }
        if made.waiting(mc) != Value::FALSE {
            // Its last yield came from a coroutine inside it.
            return self.rejoin(mc, made);
        }
        let co = Value::object(mc, made);
        let away = self.away(mc, co).ok_or(ERR_INVALID_ARG)?;
        if state == CORO_NEW {
            Self::write_body(away.segment.item_slots::<slot::u64>(mc).words(), made.proc(mc))?;
            // An ended coroutine must not keep its body, and all the code that the body reaches, alive.
            made.set_proc(mc, Value::FALSE);
        }
        let used = self.used()?;
        let resumer = Value::from_bits(self.current);
        self.save(mc, resumer, used, self.window.frame.get());
        made.set_resumer(mc, resumer);
        made.set_state(mc, next_state);
        self.go_on(mc, co, away);
        i32::try_from(away.frame).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    /// Does the work of [`suspend`].
    fn suspend<'gc>(&mut self, mc: &Mutation<'gc>, value: Value<'gc>) -> Result<i32, i32> {
        let taken = self.take_values(mc, value)?;
        let refused = match Value::from_bits(self.current).downcast::<WasmCoroutine>(mc) {
            Some(running) if running.tags(mc) != Value::NULL => return self.yield_through(mc, value, taken),
            Some(running) => self.refuses_yield(mc, running),
            None => Some(Fault::NoCoroutine),
        };
        let moved = if refused.is_some() {
            Err(ERR_INVALID_ARG)
        } else {
            self.leave(mc, CORO_SUSPENDED)
        };
        self.put_taken(mc, taken, moved)?;
        self.switched_suspend(mc, moved, value, refused.unwrap_or(Fault::NoCoroutine))
    }

    /// Returns why a yield cannot leave the running coroutine `co`, if it cannot.
    fn refuses_yield<'gc>(&self, mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>) -> Option<Fault> {
        if co.state(mc) == CORO_CLOSING {
            return Some(Fault::NotPending);
        }
        if Value::object(mc, co).to_bits() == self.pinned {
            return Some(Fault::NoCoroutine);
        }
        None
    }

    /// Returns the values on top of the stack, the window's `count` of them, as a return passes them on: a single one is popped, and
    /// anything else stays there and is `VALUES`.
    fn counted_value<'gc>(&self, mc: &Mutation<'gc>) -> Result<Value<'gc>, i32> {
        if self.window.count.get() != 1 {
            return Ok(Value::VALUES);
        }
        let (words, first) = self.arguments(mc, 1)?;
        let only = words.get(first).ok_or(ERR_OUT_OF_BOUNDS)?.get();
        self.pop(1);
        Ok(Value::from_bits(only))
    }

    /// Leaves the running coroutine in `state`, suspended or dead, and moves back to its resumer. Returns the resumer's top
    /// record.
    fn leave<'gc>(&mut self, mc: &Mutation<'gc>, state: u32) -> Result<i32, i32> {
        let made = Value::from_bits(self.current).downcast::<WasmCoroutine>(mc).ok_or(ERR_INVALID_ARG)?;
        let top = self.used()?;
        let frame = self.window.frame.get();
        if state == CORO_SUSPENDED && (!frame.is_multiple_of(SLOT) || frame >= top * SLOT) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let resumer = made.resumer(mc);
        let away = self.away(mc, resumer).ok_or(ERR_INVALID_ARG)?;
        let resumed = i32::try_from(away.frame).map_err(|_| ERR_OUT_OF_BOUNDS)?;
        // A dead or failed coroutine keeps no frames and no segment, so the collector frees them and what they held.
        let dead = state == CORO_DEAD || state == CORO_FAILED;
        let (kept, kept_frame) = if dead {
            (0, 0)
        } else {
            (top, frame)
        };
        self.save(mc, Value::from_bits(self.current), kept, kept_frame);
        made.set_state(mc, state);
        made.set_resumer(mc, Value::FALSE);
        if dead {
            self.drop_segment(mc, made);
        }
        self.go_on(mc, resumer, away);
        Ok(resumed)
    }

    /// Makes a segment of `slots` slots that starts with a start record.
    fn start_segment<'gc>(mc: &Mutation<'gc>, slots: u32) -> Result<Gc<'gc, Segment>, i32> {
        // The segment starts with every slot void.
        mc.spend_work(u64::from(slots)).map_err(code)?;
        let segment = Segment::new(mc, slots as usize).map_err(code)?;
        Self::write_start(segment.item_slots::<slot::u64>(mc).words())?;
        Ok(segment)
    }

    /// Takes its segment from `co`, which has ended, so that the next collection can free it.
    fn drop_segment<'gc>(&mut self, mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>) {
        if co.seen(mc) == self.epoch {
            // Compiled code wrote the segment without a write barrier, and the stack may be on it. The next settle clears it.
            self.handed.push((co.segment(mc).to_bits(), 0));
        }
        co.set_segment(mc, Value::FALSE);
    }

    fn grow<'gc>(&mut self, mc: &Mutation<'gc>, slots: usize) -> Result<i32, i32> {
        let top = self.used()?;
        let owner = Value::from_bits(self.current);
        let (old, _) = self.place(mc, owner).ok_or(ERR_INVALID_ARG)?;
        let wanted = top.checked_add(slots).ok_or(ERR_OUT_OF_BOUNDS)?;
        let least = wanted.max(old.len(mc).saturating_mul(2));
        let mut len = least;
        let (grower, used) = std::mem::take(&mut self.regrow);
        if grower == self.current {
            len = len.max(used);
        }
        // Copying the frames costs one unit a slot, and the new segment starts with every slot void.
        mc.spend_work(len as u64).map_err(code)?;
        let mut made = Segment::new(mc, len);
        if made.is_err() && len > least {
            len = least;
            made = Segment::new(mc, len);
        }
        let segment = made.map_err(code)?;
        crate::note_allocated(len.saturating_mul(SLOT));
        let frames = old.slots(mc).slice(0..top).ok_or(ERR_OUT_OF_BOUNDS)?;
        segment.slots(mc).slice(0..top).ok_or(ERR_OUT_OF_BOUNDS)?.copy_from(mc, frames);
        self.go_on_in(mc, segment, top);
        Ok(OK)
    }

    /// Makes `segment` the running program's segment, with its first `top` slots in use.
    fn go_on_in<'gc>(&mut self, mc: &Mutation<'gc>, segment: Gc<'gc, Segment>, top: usize) {
        self.give_segment(mc, Value::from_bits(self.current), segment, top);
        self.show(mc, segment, top);
    }

    /// Makes `segment` the segment of `owner`, a coroutine or `#f` for the main program, with its first `top` slots in use.
    fn give_segment<'gc>(&mut self, mc: &Mutation<'gc>, owner: Value<'gc>, segment: Gc<'gc, Segment>, top: usize) {
        let made = Value::object(mc, segment);
        match owner.downcast::<WasmCoroutine>(mc) {
            Some(co) => co.set_segment(mc, made),
            None => {
                self.main = made.to_bits();
                mc.set_root(Root::Main as usize, made);
            }
        }
        self.save_top(mc, owner, top);
    }

    /// Leaves the running segment, whose first `used` slots hold records, to a continuation. The program goes on in a new segment
    /// of [`FRESH_SLOTS`] more than the first `kept` slots, which are copied. Nothing may write the old one again.
    #[inline(never)]
    fn hand_over(&mut self, mc: &Mutation<'_>, kept: usize, used: usize) -> Result<(), i32> {
        let (old, _) = self.place(mc, Value::from_bits(self.current)).ok_or(ERR_INVALID_ARG)?;
        let len = kept + FRESH_SLOTS;
        mc.spend_work(len as u64).map_err(code)?;
        let segment = Segment::new(mc, len).map_err(code)?;
        crate::note_allocated(len * SLOT);
        let frames = old.slots(mc).slice(0..kept).ok_or(ERR_OUT_OF_BOUNDS)?;
        segment.slots(mc).slice(0..kept).ok_or(ERR_OUT_OF_BOUNDS)?.copy_from(mc, frames);
        self.go_on_in(mc, segment, kept);
        // The collector must know what the segment holds before it runs again.
        self.handed.push((Value::object(mc, old).to_bits(), used));
        self.regrow = (self.current, used + FRESH_SLOTS);
        Ok(())
    }
}
