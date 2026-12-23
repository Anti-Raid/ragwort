//! The libraries of Scheme that a host loads, as plain data: their sources ([`MODULES`], [`SCHEME`]) and the names that they
//! provide ([`library_of`]).

// `MODULES`, `SCHEME` and `PROVIDED`, which the build script writes from the files of the `prelude` folder.
include!(concat!(env!("OUT_DIR"), "/prelude.rs"));

/// Returns the name of the library that provides the procedure `name`, such as `scheme/list` for `car`. A report of an unbound name can
/// then say which library to require.
pub fn library_of(name: &str) -> Option<&'static str> {
    PROVIDED.binary_search_by(|&(provided, _)| provided.cmp(name)).ok().map(|index| PROVIDED[index].1)
}
