//! Externals: tokens in a program that stand for something of the host. See
//! `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.5.

use std::any::Any;
use std::cell::RefCell;

use ragwort_wasm_engine::layout::EXTERNAL_INDEXED;

use crate::host::base::{BaseHost, Export, GcRef, Slot, objects, records};
use crate::host::{Fault, Host};

#[cfg(test)]
#[path = "tests/held.rs"]
mod tests;

/// What [`Host::push_external`] reports for each value: the index of the value, its box and a little data.
pub const EXTERNAL_COST: usize = 128;

/// Reports of paced bytes are gathered until they reach this many, so that most externals need no call for theirs.
const REPORT: i64 = 8 << 10;

/// How many bytes of the host an external keeps alive. The runtime sees only the token, so it must be told.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Size {
    /// The bytes make the next collection come sooner. They may pass the runtime's memory limit.
    Paced(usize),
    /// As [`Size::Paced`], and the bytes count against the runtime's memory limit as its own data does.
    Heap(usize),
}

struct Entry {
    value: Box<dyn Any>,
    size: Size,
}

/// The values that the externals of one runtime stand for.
#[derive(Default)]
pub struct Held {
    entries: Vec<Option<Entry>>,
    free: Vec<u32>,
    /// A bit for each entry that holds a value, laid out as the runtime's marks are.
    used: Vec<u64>,
    /// The runtime's count of collections when the list was last compared with the marks.
    cycles: u32,
    /// Paced bytes not reported yet: taken, less given back.
    owed: i64,
}

impl Held {
    /// Returns how many values the list holds.
    pub fn live(&self) -> usize {
        self.entries.len() - self.free.len()
    }

    fn get(&self, index: u32) -> Option<&dyn Any> {
        let entry = self.entries.get(usize::try_from(index).ok()?)?.as_ref()?;
        Some(&*entry.value)
    }

    /// Returns the index that the next value gets.
    fn next(&self) -> Result<u32, Fault> {
        match self.free.last() {
            Some(index) => Ok(*index),
            None => u32::try_from(self.entries.len()).map_err(|_| Fault::OutOfMemory),
        }
    }

    /// Puts `entry` at the index that [`Held::next`] returned.
    fn fill(&mut self, entry: Entry) {
        let index = match self.free.pop() {
            Some(index) => {
                self.entries[index as usize] = Some(entry);
                index as usize
            }
            None => {
                self.entries.push(Some(entry));
                self.entries.len() - 1
            }
        };
        if index / 64 == self.used.len() {
            self.used.push(0);
        }
        self.used[index / 64] |= 1 << (index % 64);
    }

    /// Takes out the values whose index no external names any more, if a collection has marked since the last call.
    fn sweep(&mut self, base: &BaseHost<'_>) -> Result<Vec<Entry>, Fault> {
        let mut dead = Vec::new();
        let window = base.view_record::<records::ExternalMarks>()?;
        // While a full collection marks, a bit that is not set says nothing.
        if window.cycles() == self.cycles || base.marking()? {
            return Ok(dead);
        }
        let memory = base.view()?;
        for (position, used) in (0..).zip(&mut self.used) {
            let marked = memory.word(u64::from(window.base()) + 8 * u64::from(position))?;
            let mut unnamed = *used & !marked;
            *used &= marked;
            while unnamed != 0 {
                let index: u32 = 64 * position + unnamed.trailing_zeros();
                unnamed &= unnamed - 1;
                dead.extend(self.entries[index as usize].take());
                self.free.push(index);
            }
        }
        self.cycles = window.cycles();
        Ok(dead)
    }
}

/// The [`Held`] of a runtime. Pass it to every [`Host`] of that runtime.
#[derive(Default)]
pub struct Externals {
    held: RefCell<Held>,
}

impl Externals {
    /// Returns how many values the list holds.
    pub fn live(&self) -> usize {
        self.held.borrow().live()
    }

    /// Returns a clone of what the external `value` stands for. Fails as [`Host::read_external`] does.
    #[inline]
    pub fn find<T: Clone + 'static>(&self, value: GcRef<'_>) -> Result<T, Fault> {
        let external = value.view_cells::<objects::External>()?.ok_or(Fault::WrongType)?;
        if external.kind() != EXTERNAL_INDEXED {
            return Err(Fault::WrongType);
        }
        let indexes = self.held.borrow();
        let held = indexes.get(external.number()).ok_or(Fault::Malformed)?;
        held.downcast_ref::<T>().cloned().ok_or(Fault::WrongType)
    }

    /// Drops the values that no external names any more, and gives their bytes back. Reads one word unless a collection ran.
    pub fn clear(&self, base: &mut BaseHost<'_>) -> Result<(), Fault> {
        if self.live() == 0 {
            return Ok(());
        }
        let dead = self.held.borrow_mut().sweep(base)?;
        if dead.is_empty() {
            return Ok(());
        }
        let mut charged = 0;
        for entry in &dead {
            match entry.size {
                Size::Paced(bytes) => self.owe(-Externals::signed(bytes)),
                Size::Heap(bytes) => charged += Externals::signed(bytes),
            }
        }
        // No borrow is left, so the embedder's own drop code may run.
        drop(dead);
        if charged > 0 {
            base.call_status(Export::Charge, &[-charged as u64, 1])?;
        }
        self.report(base, 1)?;
        Ok(())
    }

    /// Makes room for one more value of `size`.
    fn reserve(&self, base: &mut BaseHost<'_>, size: Size) -> Result<u32, Fault> {
        self.clear(base)?;
        match size {
            Size::Paced(bytes) => {
                self.owe(Externals::signed(bytes));
                if self.report(base, REPORT)? {
                    self.clear(base)?;
                }
            }
            Size::Heap(bytes) => {
                let bytes = Externals::signed(bytes) as u64;
                match base.call_status(Export::Charge, &[bytes, 1]) {
                    Err(Fault::OutOfMemory) => {
                        // The runtime has collected, so what that freed may now leave enough room.
                        self.clear(base)?;
                        base.call_status(Export::Charge, &[bytes, 1])?;
                    }
                    charged => _ = charged?,
                }
            }
        }
        let index = self.held.borrow().next()?;
        if index >= base.view_record::<records::ExternalMarks>()?.len()
            && let Err(fault) = base.call_status(Export::GrowExternalMarks, &[u64::from(index) + 1])
        {
            self.give_back(base, size)?;
            return Err(fault);
        }
        Ok(index)
    }

    /// Takes back the report of a value that got no external.
    fn give_back(&self, base: &mut BaseHost<'_>, size: Size) -> Result<(), Fault> {
        match size {
            Size::Paced(bytes) => self.owe(-Externals::signed(bytes)),
            Size::Heap(bytes) => _ = base.call_status(Export::Charge, &[-Externals::signed(bytes) as u64, 1])?,
        }
        Ok(())
    }

    fn owe(&self, bytes: i64) {
        let mut held = self.held.borrow_mut();
        held.owed = held.owed.saturating_add(bytes);
    }

    /// Reports the paced bytes if they changed by `least` or more. Returns whether it did: the runtime may then have collected.
    fn report(&self, base: &mut BaseHost<'_>, least: i64) -> Result<bool, Fault> {
        let owed = self.held.borrow().owed;
        if owed.abs() < least {
            return Ok(false);
        }
        base.call_status(Export::Charge, &[owed as u64, 0])?;
        self.held.borrow_mut().owed = 0;
        Ok(true)
    }

    /// Returns `bytes` as the signed number that `gch_charge` takes. More than a runtime can address is as good as all of it.
    fn signed(bytes: usize) -> i64 {
        i64::from(u32::try_from(bytes).unwrap_or(u32::MAX))
    }
}

impl BaseHost<'_> {
    /// Returns a new external with the number `number`, of the host's kind `kind`. The number is an index if `kind` has the bit
    /// `EXTERNAL_INDEXED`: the caller must have made room for its bit with `gc_grow_external_marks`. May collect. The external is not
    /// rooted: see [`BaseHost::call_value`].
    pub fn make_external(&mut self, kind: u32, number: u32) -> Result<GcRef<'_>, Fault> {
        if !self.has_room::<objects::External>(self.view()?, 0)? {
            return self.call_value(Export::MakeExternal, &[u64::from(kind), u64::from(number)]);
        }
        if kind & EXTERNAL_INDEXED != 0 {
            let window = self.view_record::<records::ExternalMarks>()?;
            if number >= window.len() {
                return Err(Fault::OutOfRange);
            }
            let address = u64::from(window.base()) + u64::from(number / 8);
            let bits = *self.view()?.from(address)?.first().ok_or(Fault::Malformed)?;
            self.write(address as u32, &[bits | 1 << (number % 8)])?;
        }
        self.allocate::<objects::External>([kind, number], &[], &[])
    }
}

impl Host<'_> {
    /// Pushes a new external that stands for `value`, and returns its slot. May collect.
    ///
    /// A program can pass the external around, store it and give it back, but it cannot see what is behind it. The host keeps `value`
    /// until the external is collected. Reports [`EXTERNAL_COST`] bytes: use [`Host::push_external_sized`] if `value` keeps much more
    /// alive.
    ///
    /// [`Host::read_external`] gives a clone, so a clone must be cheap and must share the state of its original. Put other values in an
    /// `Rc`.
    ///
    /// Each call makes an external of its own, so two for the same state are not `equal?`. Make it once and keep it in a
    /// [`Root`](crate::host::Root) if a program may compare them.
    ///
    /// ```
    /// use std::rc::Rc;
    ///
    /// use ragwort::host::base::Slot;
    /// use ragwort::host::{Fault, Host};
    ///
    /// struct Client {
    ///     name: String,
    /// }
    ///
    /// /// Pushes a client, and reads it back.
    /// fn push_client(host: &mut Host<'_>, client: Rc<Client>) -> Result<Slot, Fault> {
    ///     let slot = host.push_external(client)?;
    ///     let client: Rc<Client> = host.read_external(slot)?;
    ///     println!("{}", client.name);
    ///     Ok(slot)
    /// }
    /// ```
    pub fn push_external<T: Clone + 'static>(&mut self, value: T) -> Result<Slot, Fault> {
        self.push_external_sized(value, Size::Paced(EXTERNAL_COST))
    }

    /// Like [`Host::push_external`], for a `value` that keeps `size` alive.
    ///
    /// Fails with [`Fault::OutOfMemory`] if a [`Size::Heap`] does not fit the memory limit, after a collection.
    pub fn push_external_sized<T: Clone + 'static>(&mut self, value: T, size: Size) -> Result<Slot, Fault> {
        let list = self.externals;
        let index = list.reserve(&mut self.base, size)?;
        let made = match self.base.make_external(EXTERNAL_INDEXED, index) {
            Ok(made) => Ok(made.word()),
            Err(fault) => Err(fault),
        };
        let pushed = match made {
            Ok(word) => self.base.push_args(&[word]),
            Err(fault) => Err(fault),
        };
        match pushed {
            Ok(slot) => {
                list.held.borrow_mut().fill(Entry { value: Box::new(value), size });
                Ok(slot)
            }
            Err(fault) => {
                list.give_back(&mut self.base, size)?;
                Err(fault)
            }
        }
    }

    /// Returns a clone of the value that the external at `slot` stands for.
    ///
    /// Fails with [`Fault::WrongType`] if there is another value at `slot`, or if the external stands for something else than a `T`.
    pub fn read_external<T: Clone + 'static>(&self, slot: Slot) -> Result<T, Fault> {
        self.externals.find(self.base.slot(slot)?)
    }

    /// Pushes an external that holds only the number `number` of the host's kind `kind`, and returns its slot. May collect.
    ///
    /// The host keeps nothing for it. Two with the same kind and number are `equal?` and the same key of a table. A kind is less than
    /// 2^14, or the call fails with [`Fault::OutOfRange`].
    pub fn push_external_id(&mut self, kind: u32, number: u32) -> Result<Slot, Fault> {
        if kind >= EXTERNAL_INDEXED {
            return Err(Fault::OutOfRange);
        }
        let made = self.base.make_external(kind, number)?.word();
        self.base.push_args(&[made])
    }

    /// Returns the kind and the number of an external that [`Host::push_external_id`] made. Fails with [`Fault::WrongType`] for any
    /// other value.
    pub fn read_external_id(&self, slot: Slot) -> Result<(u32, u32), Fault> {
        let external = self.base.view_cells::<objects::External>(slot)?.ok_or(Fault::WrongType)?;
        if external.kind() & EXTERNAL_INDEXED != 0 {
            return Err(Fault::WrongType);
        }
        Ok((external.kind(), external.number()))
    }

    /// Drops the values whose externals the runtime has collected. Each new [`Step`](crate::host::Step) does this too.
    pub fn clear_externals(&mut self) -> Result<(), Fault> {
        self.externals.clear(&mut self.base)
    }
}
