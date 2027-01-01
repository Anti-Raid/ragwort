//! Use counts: how often a variable may be used at run time, and how often a term uses it. See `Count.lean`.

/// The number of times that a variable may be used at run time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Count {
    /// Never.
    Erased,
    /// At most once.
    Once,
    Many,
}

impl Count {
    /// Returns the count of a variable that is used in two places which both run.
    pub fn plus(self, other: Self) -> Self {
        match (self, other) {
            (Self::Erased, count) | (count, Self::Erased) => count,
            _ => Self::Many,
        }
    }

    /// Returns the count of a variable that a value uses `other` times, if the value itself is used `self` times.
    pub fn times(self, other: Self) -> Self {
        match (self, other) {
            (Self::Erased, _) | (_, Self::Erased) => Self::Erased,
            (Self::Once, count) | (count, Self::Once) => count,
            (Self::Many, Self::Many) => Self::Many,
        }
    }

    /// Returns the larger count. This is the count of a variable that two branches use, of which one runs.
    pub fn larger(self, other: Self) -> Self {
        match (self, other) {
            (Self::Erased, count) | (count, Self::Erased) => count,
            (Self::Once, Self::Once) => Self::Once,
            _ => Self::Many,
        }
    }

    /// Returns whether a variable with this count may be used `uses` times.
    pub fn allows(self, uses: Self) -> bool {
        match self {
            Self::Many => true,
            Self::Once => uses != Self::Many,
            Self::Erased => uses == Self::Erased,
        }
    }
}

/// The number of times that a term uses each variable. The innermost variable comes first, and missing entries are [`Count::Erased`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Uses(Vec<Count>);

impl Uses {
    pub fn none() -> Self {
        Self(Vec::new())
    }

    /// Returns one use of the variable `index`.
    pub fn one(index: u32) -> Self {
        let mut counts = vec![Count::Erased; index as usize];
        counts.push(Count::Once);
        Self(counts)
    }

    /// Returns the uses of the variable `index`.
    pub fn of(&self, index: u32) -> Count {
        self.0.get(index as usize).copied().unwrap_or(Count::Erased)
    }

    /// Returns the uses of each variable, from the innermost one to the last one that can be used.
    pub fn counts(&self) -> &[Count] {
        &self.0
    }

    pub fn plus(&self, other: &Self) -> Self {
        let mut counts = Vec::new();
        for index in 0..self.0.len().max(other.0.len()) as u32 {
            counts.push(self.of(index).plus(other.of(index)));
        }
        Self(counts)
    }

    pub fn larger(&self, other: &Self) -> Self {
        let mut counts = Vec::new();
        for index in 0..self.0.len().max(other.0.len()) as u32 {
            counts.push(self.of(index).larger(other.of(index)));
        }
        Self(counts)
    }

    pub fn times(&self, count: Count) -> Self {
        Self(self.0.iter().map(|uses| count.times(*uses)).collect())
    }

    /// Returns the uses of the variables outside the innermost binder.
    pub fn outside(&self) -> Self {
        Self(self.0.iter().skip(1).copied().collect())
    }
}
