//! The source positions of compiled code. See [`Table`].

use ragwort_common_types::Wire;

/// One row of a compiled function's position table: the instructions from index `pc` up to the next row's `pc` come from byte `offset` of a source. `source` indexes the items of the [`Sites`](crate::objects::Sites) object that holds the table. `inlined` is the number of the [`Scope`] the instructions were inlined as part of, counted from one, or 0 for code written in the function itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct Line {
    pub pc: u32,
    pub source: u32,
    pub offset: u32,
    pub inlined: u32,
}

/// An inlined call: a procedure whose body the compiler copied into its caller. `name` indexes the items of the [`Sites`](crate::objects::Sites) object for the procedure's name, a symbol or `#f`. The remaining fields give the position of the call that was replaced, as a [`Line`] does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct Scope {
    pub name: u32,
    pub source: u32,
    pub offset: u32,
    pub inlined: u32,
}

/// The position tables of every function compiled together: the rows of all the functions, each function owning one range of them, and the inlined calls the rows refer to.
#[derive(Clone, Debug, Default, PartialEq, Eq, Wire)]
pub struct Table {
    pub lines: Box<[Line]>,
    pub scopes: Box<[Scope]>,
}
