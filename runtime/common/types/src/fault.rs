//! The faults of this crate's errors. [`Fault`] is shared with the embedder side, so the conversions live here.

use ragwort_common_shared::Fault;

use crate::Error;
use crate::gc::{OutOfMemory, OutOfWork};
use crate::table::TableError;
use crate::vector::VectorError;

impl From<OutOfWork> for Fault {
    #[inline]
    fn from(_: OutOfWork) -> Self {
        Self::OutOfFuel
    }
}

impl From<OutOfMemory> for Fault {
    #[inline]
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<VectorError> for Fault {
    #[inline]
    fn from(error: VectorError) -> Self {
        match error {
            VectorError::Immutable => Self::Immutable,
            // External vector host rejected the value; surface as WrongType.
            VectorError::Refused => Self::WrongType,
            VectorError::OutOfRange => Self::OutOfRange,
            VectorError::Arena(error) => error.into(),
        }
    }
}

impl From<TableError> for Fault {
    #[inline]
    fn from(error: TableError) -> Self {
        match error {
            TableError::Immutable => Self::Immutable,
            // External table host rejected the key or value; surface as WrongType.
            TableError::Refused => Self::WrongType,
            TableError::Arena(error) => error.into(),
        }
    }
}

impl From<Error> for Fault {
    #[inline]
    fn from(error: Error) -> Self {
        match error {
            Error::OutOfMemory => Self::OutOfMemory,
            Error::OutOfWork => Self::OutOfFuel,
            Error::Num(error) => Self::Num(error),
            Error::Str(error) => Self::Str(error),
        }
    }
}
