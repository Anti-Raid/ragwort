//! The kernel of the dependently typed ragwort checker. It checks programs in which every type argument, cast and proof is written out, and infers nothing.
//!
//! The rules are those of `Ok` in `plugins/typed-ragwort/proofs/Typekernel/TypedEquality.lean`, where they are proven to be sound. If the two disagree, Lean is right.
//!
//! | File | Lean |
//! |---|---|
//! | `count.rs` | `Count.lean` |
//! | `term.rs`, `store.rs` | `Syntax.lean` |
//! | `telescope.rs`, `module.rs` | `Syntax.lean`, `Rules.lean` |
//! | `evaluate.rs`, `compare.rs` | `Compare.lean` |
//! | `poly.rs`, `integer.rs` | `Sums.lean`, `Arithmetic.lean` |
//! | `prim.rs` | `Prim.ty` in `Rules.lean` |
//! | `assist.rs` | none: no rule uses it |
//! | `check.rs`, `program.rs`, `widen.rs`, `declare.rs`, `rule.rs` | `TypedEquality.lean`, `Checker.lean` |
//!
//! The Lean proofs do not cover this code. Tests compare the two.

mod assist;
mod check;
mod compare;
mod count;
mod declare;
mod evaluate;
mod hash;
mod integer;
mod kernel;
mod module;
mod poly;
mod prim;
mod program;
mod refusal;
mod rule;
mod show;
mod store;
mod telescope;
mod term;
mod widen;

pub use check::{Place, Running, Typing};
pub use count::{Count, Uses};
pub use kernel::Kernel;
pub use module::{Ctor, Data};
pub use refusal::{Limits, Refusal};
pub use rule::{NOT_NEEDED, Rule};
pub use store::{Context, Entry, Store};
pub use telescope::Order;
pub use term::{Base, Level, Lit, Mode, NumOp, NumRow, Parts, Prim, Term, TermId, TextId};
