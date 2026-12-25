use std::ops::{Deref, DerefMut};

use crate::gc::{Charge, Mutation, OutOfMemory};

#[cfg(test)]
#[path = "tests/scratch.rs"]
mod tests;

/// A vector stored outside the arena, for scratch space within one mutation, such as a reader's open lists.
/// Its capacity is charged to the arena's budget while it lives. A small vector doubles when it grows. Past [`ScratchVec::DOUBLING`] bytes,
/// it grows by an eighth, so a large vector holds little spare room. It cannot outlive the mutation, and no object moves during a mutation. So it
/// can hold `'gc` values without being traced.
pub struct ScratchVec<'gc, T> {
    items: Vec<T>,
    charge: Charge<'gc>,
}

impl<'gc, T> ScratchVec<'gc, T> {
    /// The size in bytes up to which a vector doubles when it grows.
    pub const DOUBLING: usize = 1 << 20;

    pub fn new(mc: &Mutation<'gc>) -> Self {
        Self { items: Vec::new(), charge: mc.charge() }
    }

    /// Reserves room for `additional` more items. Fails as an allocation does if the budget cannot cover the growth.
    pub fn reserve(&mut self, additional: usize) -> Result<(), OutOfMemory> {
        let needed = self.items.len().saturating_add(additional);
        if needed > self.items.capacity() {
            self.grow(needed)?;
        }
        Ok(())
    }

    #[cold]
    fn grow(&mut self, needed: usize) -> Result<(), OutOfMemory> {
        let capacity = self.items.capacity();
        let growth = if capacity.saturating_mul(size_of::<T>()) < Self::DOUBLING {
            capacity
        } else {
            capacity / 8
        };
        let cap = needed.max(capacity + growth).max(4);
        let bytes = cap.saturating_mul(size_of::<T>());
        self.charge.grow(bytes.saturating_sub(self.charge.bytes()))?;
        self.items.reserve_exact(cap - self.items.len());
        Ok(())
    }

    #[inline]
    pub fn push(&mut self, value: T) -> Result<(), OutOfMemory> {
        if self.items.len() == self.items.capacity() {
            self.grow(self.items.len() + 1)?;
        }
        self.items.push(value);
        Ok(())
    }

    /// Appends `additional` copies of `value`. Fails as an allocation does if the budget cannot cover the growth.
    pub fn extend_with(&mut self, additional: usize, value: T) -> Result<(), OutOfMemory>
    where
        T: Clone,
    {
        self.reserve(additional)?;
        self.items.resize(self.items.len() + additional, value);
        Ok(())
    }

    /// Appends a copy of each of `items`. Fails as an allocation does if the budget cannot cover the growth.
    pub fn extend_from_slice(&mut self, items: &[T]) -> Result<(), OutOfMemory>
    where
        T: Clone,
    {
        self.reserve(items.len())?;
        self.items.extend_from_slice(items);
        Ok(())
    }

    pub fn pop(&mut self) -> Option<T> {
        self.items.pop()
    }

    pub fn truncate(&mut self, len: usize) {
        self.items.truncate(len);
    }

    pub fn clear(&mut self) {
        self.items.clear();
    }
}

impl<T> Deref for ScratchVec<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.items
    }
}

impl<T> DerefMut for ScratchVec<'_, T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.items
    }
}
