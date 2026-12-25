//! Low-level host interface for the Ragwort Wasm runtime (`ragwort_wasm_gc.wasm`).
//!
//! - [`BaseHost`] manipulates the active coroutine's value stack (similar to Lua's C API): pushing, reading, and popping
//!   slots, and invoking runtime exports.
//! - [`Stack`] makes an object and pushes it in one look at linear memory, without a call.
//! - [`GcRef`] and [`Cells`] provide zero-copy views into values and heap objects in linear memory. Because they borrow
//!   `BaseHost` immutably, Rust's borrow checker prevents using them across any `&mut self` call that could collect or
//!   grow memory.
//! - [`RecordView`] provides zero-copy access to fixed runtime structs in linear memory (such as the allocation window or
//!   stack window).
//!
//! Built generically over [`Access`] from `ragwort-wasm-engine`.

mod host;
mod kind;
mod record;
mod stack;
mod view;

pub use host::{Addresses, BaseHost, RootSlot, Slot, Word};
pub use kind::Kind;
pub use ragwort_wasm_engine::{Access, Export, layout::ObjectType};
pub use record::{FixedRecord, InlineRecord, RecordView, records};
pub use stack::Stack;
pub use view::{Cells, GcRef, InlineObj, MemoryView, objects};
