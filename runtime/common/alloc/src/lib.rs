//! Vectors for data that is all freed at once, such as the trees that a compiler builds for one form.
//!
//! With the `bumpalo` feature, they are allocated in an [`Arena`], and their memory is freed when the arena is dropped.
//! Without the feature, they are standard vectors, and an arena holds nothing. Code that uses them is the same either way.

#[cfg(test)]
#[path = "tests/lib.rs"]
mod tests;

use std::fmt;
#[cfg(not(feature = "bumpalo"))]
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};

/// An arena that [`Vec`]s are allocated in.
#[derive(Default)]
pub struct Arena {
    #[cfg(feature = "bumpalo")]
    bump: bumpalo::Bump,
}

impl Arena {
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns an empty vector in the arena.
    pub fn vec<T>(&self) -> Vec<'_, T> {
        Vec::new_in(self)
    }

    /// Returns a vector in the arena that holds `count` copies of `value`.
    pub fn vec_of<T: Clone>(&self, value: T, count: usize) -> Vec<'_, T> {
        Vec::from_iter_in(std::iter::repeat_n(value, count), self)
    }

    /// Returns the number of bytes that the arena has allocated. Without the `bumpalo` feature, this is always 0.
    pub fn allocated(&self) -> usize {
        #[cfg(feature = "bumpalo")]
        let bytes = self.bump.allocated_bytes();
        #[cfg(not(feature = "bumpalo"))]
        let bytes = 0;
        bytes
    }

    /// Returns the number of bytes of the arena that are in use. Unlike [`Arena::allocated`], it leaves out the free room of the
    /// newest chunk. Without the `bumpalo` feature, this is always 0.
    pub fn used(&self) -> usize {
        #[cfg(feature = "bumpalo")]
        let bytes = self.bump.allocated_bytes().saturating_sub(self.bump.chunk_capacity());
        #[cfg(not(feature = "bumpalo"))]
        let bytes = 0;
        bytes
    }
}

impl fmt::Debug for Arena {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("Arena").field("allocated", &self.allocated()).finish()
    }
}

/// A growable vector that is allocated in an arena.
pub struct Vec<'a, T> {
    #[cfg(feature = "bumpalo")]
    inner: bumpalo::collections::Vec<'a, T>,
    #[cfg(not(feature = "bumpalo"))]
    inner: std::vec::Vec<T>,
    #[cfg(not(feature = "bumpalo"))]
    arena: PhantomData<&'a Arena>,
}

impl<'a, T> Vec<'a, T> {
    pub fn new_in(arena: &'a Arena) -> Self {
        Self::with_capacity_in(0, arena)
    }

    pub fn with_capacity_in(capacity: usize, arena: &'a Arena) -> Self {
        #[cfg(feature = "bumpalo")]
        let vector = Vec { inner: bumpalo::collections::Vec::with_capacity_in(capacity, &arena.bump) };
        #[cfg(not(feature = "bumpalo"))]
        let vector = {
            let _ = arena;
            Vec { inner: std::vec::Vec::with_capacity(capacity), arena: PhantomData }
        };
        vector
    }

    pub fn from_iter_in(iter: impl IntoIterator<Item = T>, arena: &'a Arena) -> Self {
        let iter = iter.into_iter();
        let mut vector = Self::with_capacity_in(iter.size_hint().0, arena);
        vector.extend(iter);
        vector
    }

    pub fn as_slice(&self) -> &[T] {
        &self.inner
    }

    pub fn push(&mut self, value: T) {
        self.inner.push(value);
    }

    pub fn remove(&mut self, at: usize) -> T {
        self.inner.remove(at)
    }

    pub fn truncate(&mut self, len: usize) {
        self.inner.truncate(len);
    }
}

impl<T> Deref for Vec<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.inner
    }
}

impl<T> DerefMut for Vec<'_, T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.inner
    }
}

impl<T> AsRef<[T]> for Vec<'_, T> {
    fn as_ref(&self) -> &[T] {
        self
    }
}

impl<T> AsMut<[T]> for Vec<'_, T> {
    fn as_mut(&mut self) -> &mut [T] {
        self
    }
}

impl<T> Extend<T> for Vec<'_, T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        self.inner.extend(iter);
    }
}

impl<T: Clone> Clone for Vec<'_, T> {
    fn clone(&self) -> Self {
        Vec {
            inner: self.inner.clone(),
            #[cfg(not(feature = "bumpalo"))]
            arena: PhantomData,
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for Vec<'_, T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_slice().fmt(formatter)
    }
}

impl<T: PartialEq> PartialEq for Vec<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for Vec<'_, T> {}

/// An iterator that moves the elements out of a [`Vec`].
pub struct IntoIter<'a, T> {
    #[cfg(feature = "bumpalo")]
    inner: bumpalo::collections::vec::IntoIter<'a, T>,
    #[cfg(not(feature = "bumpalo"))]
    inner: std::vec::IntoIter<T>,
    #[cfg(not(feature = "bumpalo"))]
    arena: PhantomData<&'a Arena>,
}

impl<T> Iterator for IntoIter<'_, T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.inner.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl<T> DoubleEndedIterator for IntoIter<'_, T> {
    fn next_back(&mut self) -> Option<T> {
        self.inner.next_back()
    }
}

impl<T> ExactSizeIterator for IntoIter<'_, T> {}

impl<'a, T> IntoIterator for Vec<'a, T> {
    type Item = T;
    type IntoIter = IntoIter<'a, T>;

    fn into_iter(self) -> IntoIter<'a, T> {
        IntoIter {
            inner: self.inner.into_iter(),
            #[cfg(not(feature = "bumpalo"))]
            arena: PhantomData,
        }
    }
}

impl<'v, T> IntoIterator for &'v Vec<'_, T> {
    type Item = &'v T;
    type IntoIter = std::slice::Iter<'v, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'v, T> IntoIterator for &'v mut Vec<'_, T> {
    type Item = &'v mut T;
    type IntoIter = std::slice::IterMut<'v, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

/// Methods that collect an iterator into a [`Vec`] in an arena.
pub trait CollectIn: Iterator + Sized {
    fn collect_in(self, arena: &Arena) -> Vec<'_, Self::Item> {
        Vec::from_iter_in(self, arena)
    }

    /// Collects the `Ok` values into a [`Vec`]. Stops at the first `Err` and returns it.
    fn try_collect_in<T, E>(self, arena: &Arena) -> Result<Vec<'_, T>, E>
    where
        Self: Iterator<Item = Result<T, E>>,
    {
        let mut vector = Vec::with_capacity_in(self.size_hint().0, arena);
        for item in self {
            vector.push(item?);
        }
        Ok(vector)
    }
}

impl<I: Iterator> CollectIn for I {}

/// Creates a [`Vec`] in `arena` that holds the given elements: `vec_in![arena; a, b, c]`.
#[macro_export]
macro_rules! vec_in {
    ($arena:expr; $($x:expr),* $(,)?) => {
        $crate::Vec::from_iter_in([$($x),*], $arena)
    };
}
