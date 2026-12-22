//! The base layer of a host of the wasm runtime (`ragwort_wasm_gc.wasm`).
//!
//! - [`BaseHost`] works on the runtime's current stack as Lua's C API does: it pushes, reads and pops slots, and calls exports.
//! - [`GcRef`] and [`Cells`] read values and objects in place. They borrow the host, so none is used after a call that may
//!   free or move its object.
//! - [`RecordView`] reads the runtime's records in place, such as the bump-allocation window.
//!
//! It runs on any engine that implements the traits of `ragwort-wasm-engine`.

mod base;
mod kind;
mod record;
mod view;

pub use base::{Addresses, BaseHost, Slot, Word};
pub use kind::Kind;
pub use ragwort_wasm_engine::{Access, Export, layout::ObjectType};
pub use record::{FixedRecord, InlineRecord, RecordView, records};
pub use view::{Cells, GcRef, InlineObj, objects};
