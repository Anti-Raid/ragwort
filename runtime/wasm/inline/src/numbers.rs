//! Arithmetic on numbers whose words hold them, without a runtime call.
//!
//! A fixnum's word is the integer shifted left by one, so most operations work on the words themselves.

use wasm_encoder::{BlockType, InstructionSink, ValType};

use super::{EXACT_INTEGERS, FastPaths, FloatOp};
use ragwort_wasm_layout::FIXNUM_MASK;

/// The largest fixnum is one less than this, and the smallest is its negative.
const FIXNUM_END: i64 = 1 << 62;

/// The integers up to this have an inexact square root that is an integer only if they are squares.
const EXACT_ROOTS: i64 = 1 << 50;

/// An operation of [`FastPaths::fixnums`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum FixnumOp {
    Add,
    Sub,
    Mul,
    Quotient,
    Remainder,
    Modulo,
    FloorQuotient,
    And,
    Or,
    Xor,
    Not,
    /// Shifts left by a positive second operand, and right by a negative one.
    Shift,
    Max,
    Min,
    Abs,
    Negate,
    /// Returns the operand, as rounding does.
    Same,
}

impl FixnumOp {
    /// Returns whether the operation has inline code for the constant `second` as its second operand.
    pub fn takes(self, second: i64) -> bool {
        match self {
            FixnumOp::Quotient | FixnumOp::Remainder | FixnumOp::Modulo | FixnumOp::FloorQuotient => second != 0,
            FixnumOp::Shift => second < 62,
            _ => true,
        }
    }

    /// Returns whether the code is so long that sites share it as [`super::Helper::Fixnums`]. `constant` is as for [`FastPaths::fixnums`].
    pub fn is_shared(self, constant: Option<i64>) -> bool {
        match self {
            FixnumOp::Quotient | FixnumOp::Remainder | FixnumOp::Modulo | FixnumOp::FloorQuotient | FixnumOp::Shift => constant.is_none(),
            _ => false,
        }
    }
}

impl FastPaths {
    /// Pushes the result of `op` on the fixnums in `operands`. It is emitted directly inside a block, which it leaves if an operand is no fixnum or the
    /// runtime must compute the result. `constant` is the second operand if the compiler knows it, and [`FixnumOp::takes`] must hold for it.
    /// Overwrites the `i64` locals `temps`.
    pub fn fixnums(&self, code: &mut InstructionSink<'_>, op: FixnumOp, operands: &[u32], constant: Option<i64>, temps: [u32; 2]) {
        let first = operands[0];
        let second = operands[operands.len() - 1];
        code.local_get(first);
        if operands.len() == 2 && constant.is_none() {
            code.local_get(second).i64_or();
        }
        code.i64_const(FIXNUM_MASK as i64).i64_and().i32_wrap_i64().br_if(0);
        let [result, other] = temps;
        match op {
            FixnumOp::Add | FixnumOp::Sub => {
                code.local_get(first).local_get(second);
                if op == FixnumOp::Add {
                    code.i64_add().local_set(result);
                } else {
                    code.i64_sub().local_set(result);
                }
                Self::check_sum(code, op, first, second, constant, result);
                code.local_get(result);
            }
            FixnumOp::Mul => match constant {
                Some(factor) => Self::multiply_by(code, first, factor),
                None => Self::multiply(code, first, second, temps),
            },
            FixnumOp::Quotient => {
                Self::divide(code, first, second, constant, result);
                code.local_get(result).i64_const(1).i64_shl();
            }
            FixnumOp::Remainder => {
                Self::check_divisor(code, second, constant);
                code.local_get(first).local_get(second).i64_rem_s();
            }
            FixnumOp::Modulo => match constant {
                Some(divisor) if divisor > 0 && divisor & (divisor - 1) == 0 => {
                    code.local_get(first).i64_const(2 * divisor - 1).i64_and();
                }
                _ => {
                    Self::check_divisor(code, second, constant);
                    code.local_get(first).local_get(second).i64_rem_s().local_tee(result);
                    // The remainder has the sign of the dividend, and the result has that of the divisor.
                    code.local_get(second).i64_const(0);
                    Self::signs_differ(code, result, second);
                    code.select().i64_add();
                }
            },
            FixnumOp::FloorQuotient => {
                Self::divide(code, first, second, constant, result);
                code.local_get(first).local_get(second).i64_rem_s().local_set(other);
                code.local_get(result);
                Self::signs_differ(code, other, second);
                code.i64_extend_i32_u().i64_sub().i64_const(1).i64_shl();
            }
            FixnumOp::And => {
                code.local_get(first).local_get(second).i64_and();
            }
            FixnumOp::Or => {
                code.local_get(first).local_get(second).i64_or();
            }
            FixnumOp::Xor => {
                code.local_get(first).local_get(second).i64_xor();
            }
            FixnumOp::Not => {
                code.local_get(first).i64_const(-2).i64_xor();
            }
            FixnumOp::Shift => match constant {
                Some(count) if count > 0 => Self::shift_left(code, first, count, result),
                Some(count) => {
                    code.local_get(first).i64_const(count.max(-63).wrapping_neg()).i64_shr_s().i64_const(-2).i64_and();
                }
                None => Self::shift(code, first, second, temps),
            },
            FixnumOp::Max => {
                code.local_get(second).local_get(first).local_get(second).local_get(first).i64_gt_s().select();
            }
            FixnumOp::Min => {
                code.local_get(second).local_get(first).local_get(second).local_get(first).i64_lt_s().select();
            }
            FixnumOp::Abs => {
                code.local_get(first).i64_const(63).i64_shr_s().local_tee(result).local_get(first).i64_xor().local_get(result).i64_sub().local_tee(result);
                // The smallest fixnum has no negative.
                code.i64_const(0).i64_lt_s().br_if(0).local_get(result);
            }
            FixnumOp::Negate => {
                code.local_get(first).i64_const(i64::MIN).i64_eq().br_if(0);
                code.i64_const(0).local_get(first).i64_sub();
            }
            FixnumOp::Same => {
                code.local_get(first);
            }
        }
    }

    /// Leaves the block around it if the sum or difference in `result` overflowed.
    fn check_sum(code: &mut InstructionSink<'_>, op: FixnumOp, first: u32, second: u32, constant: Option<i64>, result: u32) {
        if let Some(second) = constant {
            // The result goes up or down from the first operand, as the sign of the constant tells.
            code.local_get(result).local_get(first);
            if (second >= 0) == (op == FixnumOp::Add) {
                code.i64_lt_s().br_if(0);
            } else {
                code.i64_gt_s().br_if(0);
            }
            return;
        }
        // A sum overflows if both operands differ in sign from it, and a difference if the operands differ in sign and it differs from the first.
        code.local_get(first).local_get(result).i64_xor().local_get(second);
        if op == FixnumOp::Add {
            code.local_get(result);
        } else {
            code.local_get(first);
        }
        code.i64_xor().i64_and().i64_const(0).i64_lt_s().br_if(0);
    }

    /// Pushes whether the `i64` in local `remainder` is not 0 and has another sign than the one in `divisor`, as an `i32`.
    fn signs_differ(code: &mut InstructionSink<'_>, remainder: u32, divisor: u32) {
        code.local_get(remainder).local_get(divisor).i64_xor().i64_const(0).i64_lt_s();
        code.local_get(remainder).i64_const(0).i64_ne().i32_and();
    }

    /// Leaves the block around it if the divisor is 0.
    fn check_divisor(code: &mut InstructionSink<'_>, divisor: u32, constant: Option<i64>) {
        if constant.is_none() {
            code.local_get(divisor).i64_eqz().br_if(0);
        }
    }

    /// Divides the words in `first` and `second`, and puts the quotient, which is no word, into `result`. Leaves the block around it if there is none.
    fn divide(code: &mut InstructionSink<'_>, first: u32, second: u32, constant: Option<i64>, result: u32) {
        Self::check_divisor(code, second, constant);
        // The word of -1 is -2, so the division itself cannot overflow.
        code.local_get(first).local_get(second).i64_div_s().local_set(result);
        if constant.is_none_or(|divisor| divisor == -1) {
            code.local_get(result).i64_const(FIXNUM_END).i64_eq().br_if(0);
        }
    }

    /// Pushes the product of two fixnums, or leaves the block around it if that is no fixnum.
    fn multiply(code: &mut InstructionSink<'_>, first: u32, second: u32, temps: [u32; 2]) {
        let [left, right] = temps;
        code.local_get(first).i64_const(1).i64_shr_s().local_set(left);
        code.local_get(second).i64_const(1).i64_shr_s().local_set(right);
        // With 65 leading sign bits together, the product is at most 2^63 away from 0. That one wraps, and is no fixnum either way.
        for factor in [left, right] {
            code.local_get(factor).local_get(factor).i64_const(63).i64_shr_s().i64_xor().i64_clz();
        }
        code.i64_add().i64_const(65).i64_lt_u().br_if(0);
        code.local_get(left).local_get(right).i64_mul().local_tee(left).i64_const(1).i64_shl().local_tee(right);
        code.i64_const(1).i64_shr_s().local_get(left).i64_ne().br_if(0).local_get(right);
    }

    /// Pushes the product of the fixnum in `first` and `factor`, or leaves the block around it if that is no fixnum.
    fn multiply_by(code: &mut InstructionSink<'_>, first: u32, factor: i64) {
        if factor != 0 {
            // The words from `-limit` to `limit` have a product that fits.
            let limit = 2 * ((FIXNUM_END - 1) / factor.abs());
            code.local_get(first).i64_const(limit).i64_add().i64_const(limit.wrapping_mul(2)).i64_gt_u().br_if(0);
        }
        code.local_get(first).i64_const(factor).i64_mul();
    }

    /// Pushes the fixnum in `first` shifted left by `count`, which is from 1 to 61, or leaves the block around it if that is no fixnum.
    fn shift_left(code: &mut InstructionSink<'_>, first: u32, count: i64, result: u32) {
        code.local_get(first).i64_const(count).i64_shl().local_tee(result);
        code.i64_const(count).i64_shr_s().local_get(first).i64_ne().br_if(0).local_get(result);
    }

    /// Pushes the fixnum in `first` shifted by the one in `second`, or leaves the block around it if that is no fixnum.
    fn shift(code: &mut InstructionSink<'_>, first: u32, second: u32, temps: [u32; 2]) {
        let [result, count] = temps;
        code.local_get(second).i64_const(1).i64_shr_s().local_tee(count);
        code.i64_const(0).i64_lt_s().if_(BlockType::Result(ValType::I64));
        // Wasm takes the count modulo 64.
        code.local_get(first).i64_const(0).local_get(count).i64_sub().i64_const(63);
        code.local_get(count).i64_const(-63).i64_gt_s().select().i64_shr_s().i64_const(-2).i64_and();
        code.else_();
        code.local_get(count).i64_const(62).i64_ge_s().br_if(1);
        code.local_get(first).local_get(count).i64_shl().local_tee(result);
        code.local_get(count).i64_shr_s().local_get(first).i64_ne().br_if(1).local_get(result);
        code.end();
    }

    /// Pushes the fixnum that equals the `f64` whose bits are in the `i64` local `bits`. Branches to the label `leave` if there is none.
    pub fn exact_integer(&self, code: &mut InstructionSink<'_>, bits: u32, leave: u32) {
        code.local_get(bits).f64_reinterpret_i64().f64_trunc().local_get(bits).f64_reinterpret_i64().f64_ne().br_if(leave);
        code.local_get(bits).f64_reinterpret_i64().f64_abs().f64_const((FIXNUM_END as f64).into()).f64_ge().br_if(leave);
        code.local_get(bits).f64_reinterpret_i64().i64_trunc_f64_s().i64_const(1).i64_shl();
    }

    /// Emits the body of [`super::Helper::Fixnums`].
    pub(super) fn fixnum_operation(&self, code: &mut InstructionSink<'_>, op: FixnumOp, wide: u32) {
        code.block(BlockType::Empty);
        self.fixnums(code, op, &[0, 1], None, [self.result, wide]);
        code.return_().end().i64_const(ragwort_wasm_layout::BROKEN as i64);
    }

    /// Emits the body of [`super::Helper::Float`] for an operation with one operand.
    pub(super) fn float_function(&self, code: &mut InstructionSink<'_>, op: FloatOp) {
        let (value, bits) = (0, self.result);
        code.block(BlockType::Empty);
        code.local_get(value).i64_const(FIXNUM_MASK as i64).i64_and().i64_eqz().if_(BlockType::Empty);
        match op {
            FloatOp::Inexact => {
                code.block(BlockType::Empty);
                code.local_get(value).i64_const(1).i64_shr_s().f64_convert_i64_s();
                self.return_float(code);
                code.end();
            }
            FloatOp::Sqrt => {
                code.local_get(value).i64_const(2 * EXACT_ROOTS).i64_gt_u().br_if(1);
                code.block(BlockType::Empty);
                Self::integer_root(code, value);
                code.i64_trunc_f64_s().local_tee(bits).local_get(bits).i64_mul().i64_const(1).i64_shl().local_get(value).i64_ne().br_if(0);
                code.local_get(bits).i64_const(1).i64_shl().return_().end();
                code.block(BlockType::Empty);
                Self::integer_root(code, value);
                self.return_float(code);
                code.end();
            }
            // The site has the code for the fixnums that the others take.
            _ => {}
        }
        code.br(1).end();
        self.are_flonums(code, &[value]);
        code.i32_eqz().br_if(0);
        self.unpack_flonum(code, value, 0);
        if op == FloatOp::Exact {
            code.i64_reinterpret_f64().local_set(bits);
            self.exact_integer(code, bits, 0);
            code.return_();
        } else {
            // The root of a negative number is a NaN here, which has no word.
            op.emit(code);
            self.return_float(code);
        }
        code.end().i64_const(ragwort_wasm_layout::BROKEN as i64);
    }

    /// Pushes the square root of the fixnum in `value` as an `f64`.
    fn integer_root(code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(1).i64_shr_s().f64_convert_i64_s().f64_sqrt();
    }

    /// Pushes the number in local `value` as an `f64`, for an operand of a run of operations. Branches to the label `leave` for a value that is neither a fixnum nor
    /// a flonum in the word itself, for an infinity or a NaN, for an integer that no `f64` holds exactly, and for exact 0 unless `zero`.
    pub fn unpack_number(&self, code: &mut InstructionSink<'_>, value: u32, zero: bool, leave: u32) {
        self.are_flonums(code, &[value]);
        code.if_(BlockType::Result(ValType::F64));
        self.unpack_flonum(code, value, leave + 1);
        code.else_();
        code.local_get(value).i64_const(FIXNUM_MASK as i64).i64_and().i32_wrap_i64().br_if(leave + 1);
        if !zero {
            code.local_get(value).i64_eqz().br_if(leave + 1);
        }
        code.local_get(value).i64_const(1).i64_shr_s().i64_const(EXACT_INTEGERS).i64_add();
        code.i64_const(2 * EXACT_INTEGERS).i64_gt_u().br_if(leave + 1);
        code.local_get(value).i64_const(1).i64_shr_s().f64_convert_i64_s().end();
    }

    /// Pushes whether the values in `first` and `second` are both fixnums, as an `i32`.
    pub fn are_fixnums(&self, code: &mut InstructionSink<'_>, first: u32, second: u32) {
        code.local_get(first).local_get(second).i64_or().i64_const(FIXNUM_MASK as i64).i64_and().i64_eqz();
    }
}
