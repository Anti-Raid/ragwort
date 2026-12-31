//! Declared data types. See `Ctor`, `Data` and `Module` in `Rules.lean`.

use crate::term::TermId;

/// A constructor of a data type.
#[derive(Clone, Debug)]
pub struct Ctor {
    /// The type of the constructor. It takes the parameters of the data type, which are erased, and then the fields.
    pub ty: TermId,
    /// Whether each parameter and field is mutable.
    pub cells: Vec<bool>,
}

/// A `struct:`, which has one constructor, or an `enum:`.
///
/// The elaborator works out the flags, and the kernel checks them. In the lists with a flag for each parameter, missing entries count as `false`.
#[derive(Clone, Debug)]
pub struct Data {
    /// The parameters, and the sort of the type.
    pub ty: TermId,
    pub ctors: Vec<Ctor>,
    /// For each parameter, whether the fields use it only as the type of a value. A type may contain itself below such a parameter, as in a tree with a list of
    /// trees.
    pub positive: Vec<bool>,
    /// Whether untyped code can use the values, if it can use those of the parameters.
    pub safe: bool,
    /// For each parameter, whether that is so only if it is `Any` itself, as for a vector that untyped code can write.
    pub exact: Vec<bool>,
    /// For each parameter, whether a value keeps its type when this parameter gets wider: a `(List Int)` is a `(List Number)`.
    pub covariant: Vec<bool>,
}

impl Data {
    /// Returns whether no field is mutable.
    pub fn frozen(&self) -> bool {
        self.ctors.iter().all(|ctor| !ctor.cells.contains(&true))
    }

    pub(crate) fn is_positive(&self, parameter: u32) -> bool {
        self.positive.get(parameter as usize) == Some(&true)
    }

    pub(crate) fn is_exact(&self, parameter: u32) -> bool {
        self.exact.get(parameter as usize) == Some(&true)
    }

    pub(crate) fn is_covariant(&self, parameter: u32) -> bool {
        self.covariant.get(parameter as usize) == Some(&true)
    }
}

/// The data types that a program can use. [`Kernel::declare`](crate::Kernel::declare) checks them and adds them.
#[derive(Clone, Debug, Default)]
pub(crate) struct Module {
    pub(crate) data: Vec<Data>,
    /// The types of the operations of the runtime. See [`Kernel::declare_host`](crate::Kernel::declare_host).
    pub(crate) host: Vec<TermId>,
}

impl Module {
    pub(crate) fn ctor(&self, data: u32, ctor: u32) -> Option<&Ctor> {
        self.data.get(data as usize)?.ctors.get(ctor as usize)
    }
}
