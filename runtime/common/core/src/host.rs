//! The declarations of host calls, which the compiler reads.

use ragwort_common_types::Wire;
use ragwort_common_types::wire::{Malformed, Reader, Writer, shape_of};

use crate::ExpectedArity;

bitflags::bitflags! {
    /// What the compiler may assume about the calls of a host function. Nothing else is trusted.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct HostFlags: u8 {
        /// A call whose result is unused can be dropped. The function must then have no effect that matters, and it must not
        /// refuse its arguments: the error of a dropped call is lost.
        const DISCARD = 1;
        /// Calls have no effect that another such call could see, so they can run in any order. A call may still fault.
        const REORDER = 1 << 1;
        /// The call runs for its first argument: a procedure, a symbol, or a pair whose car is a symbol. Its errors are named
        /// after that argument and do not list it. See `Traits::FOR_FIRST` of `ragwort-common-core`.
        const FOR_FIRST = 1 << 2;
    }
}

/// The declaration of a host call: the name that a program calls it by, the numbers of arguments it takes, and its flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostDef {
    pub name: &'static str,
    pub arity: ExpectedArity,
    pub flags: HostFlags,
}

/// A prebuilt module stores the flags of the host calls that it calls.
impl Wire for HostFlags {
    const SHAPE: u64 = shape_of("HostFlags");

    fn write(&self, out: &mut Writer) {
        out.u8(self.bits());
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        HostFlags::from_bits(input.u8()?).ok_or(Malformed)
    }
}
