//! The instructions of the bytecode VM that run an intrinsic. See [`BytecodeOps`].

use ragwort_bytecode_core::op::{Compare, Op};
use ragwort_common_intrinsics::Intrinsic;

/// Bytecode-VM instruction mappings for [`Intrinsic`].
pub trait BytecodeOps: Sized {
    /// Returns the instruction that runs the intrinsic on register `a` into `dst`: its own instruction if it has one.
    fn op1(self, dst: u8, a: u8) -> Op;
    /// Returns the specialized binary instruction for the intrinsic if one exists, otherwise [`Op::Intrinsic2`].
    fn op2(self, dst: u8, a: u8, b: u8) -> Op;
    /// Returns the intrinsic that a specialized instruction stands for (e.g. `Add` -> `Intrinsic::Add`), or `None`.
    fn of_own_op(op: Op) -> Option<Self>;
    /// Maps a comparison intrinsic to its [`Compare`] variant, if any.
    fn compare(self) -> Option<Compare>;
    /// Returns the intrinsic of the comparison `compare`.
    fn of_compare(compare: Compare) -> Self;
}

impl BytecodeOps for Intrinsic {
    fn op1(self, dst: u8, a: u8) -> Op {
        match self {
            Intrinsic::Car => Op::Car { dst, a },
            Intrinsic::Cdr => Op::Cdr { dst, a },
            _ => Op::Intrinsic1 { dst, a, intrinsic: self.to_u16() },
        }
    }

    fn op2(self, dst: u8, a: u8, b: u8) -> Op {
        match self {
            Intrinsic::Add => Op::Add { dst, a, b },
            Intrinsic::Sub => Op::Sub { dst, a, b },
            Intrinsic::Mul => Op::Mul { dst, a, b },
            Intrinsic::VectorRef => Op::VectorRef { dst, a, b },
            _ => Op::Intrinsic2 { dst, a, b, intrinsic: self.to_u16() },
        }
    }

    #[inline]
    fn of_own_op(op: Op) -> Option<Intrinsic> {
        Some(match op {
            Op::Add { .. } => Intrinsic::Add,
            Op::Sub { .. } => Intrinsic::Sub,
            Op::Mul { .. } => Intrinsic::Mul,
            Op::Car { .. } => Intrinsic::Car,
            Op::Cdr { .. } => Intrinsic::Cdr,
            Op::VectorRef { .. } => Intrinsic::VectorRef,
            Op::BranchCmp { compare, .. } | Op::BranchCmpImm { compare, .. } => Intrinsic::of_compare(compare),
            _ => return None,
        })
    }

    #[inline]
    fn compare(self) -> Option<Compare> {
        Some(match self {
            Intrinsic::NumEq => Compare::NumEq,
            Intrinsic::Lt => Compare::Lt,
            Intrinsic::Gt => Compare::Gt,
            Intrinsic::Le => Compare::Le,
            Intrinsic::Ge => Compare::Ge,
            Intrinsic::FxEq => Compare::FxEq,
            Intrinsic::FxLt => Compare::FxLt,
            Intrinsic::FxGt => Compare::FxGt,
            Intrinsic::FxLe => Compare::FxLe,
            Intrinsic::FxGe => Compare::FxGe,
            _ => return None,
        })
    }

    #[inline]
    fn of_compare(compare: Compare) -> Intrinsic {
        match compare {
            Compare::NumEq => Intrinsic::NumEq,
            Compare::Lt => Intrinsic::Lt,
            Compare::Gt => Intrinsic::Gt,
            Compare::Le => Intrinsic::Le,
            Compare::Ge => Intrinsic::Ge,
            Compare::FxEq => Intrinsic::FxEq,
            Compare::FxLt => Intrinsic::FxLt,
            Compare::FxGt => Intrinsic::FxGt,
            Compare::FxLe => Intrinsic::FxLe,
            Compare::FxGe => Intrinsic::FxGe,
        }
    }
}
