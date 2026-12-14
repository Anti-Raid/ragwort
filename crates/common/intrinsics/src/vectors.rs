//! Vector and bytevector intrinsics.

use ragwort_common_types::bytevector::{AnyBytevector, Bytevectors};
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::num::{Ints, Nums};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::vector::{AnyVector, EveryVector, ExternVector, Vectors};
use ragwort_common_core::HostContext;

use crate::Fuel;
use crate::Fault;


use super::{Operands, Argument, Bounds};
use crate::Intrinsic;

impl VectorsArea {
    /// Implements `(vector-ref vector k)` for a `vector` that is not a vector in the arena. Returns element `k` of an external vector. The first read of an element fetches it from the host.
    #[inline(never)]
    pub(super) fn external_ref<'gc>(mc: &Mutation<'gc>, vector: Value<'gc>, k: Value<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let vector = ExternVector::of(vector).ok_or(Fault::WrongType)?;
        let element = vector.get(mc, k.as_index()?)?.ok_or(Fault::OutOfRange)?;
        // The first read of an element can allocate, and the vector caches the element.
        Ok(fuel.made(mc, element))
    }

    /// Implements `(vector-set! vector k value)` for a `vector` that is not a vector in the arena. Passes `value` to the host of an external vector. Fails if the vector is not writable or the host rejects the value.
    #[inline(never)]
    pub(super) fn external_set<'gc>(mc: &Mutation<'gc>, vector: Value<'gc>, k: Value<'gc>, value: Value<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let vector = ExternVector::of(vector).ok_or(Fault::WrongType)?;
        vector.set(mc, k.as_index()?, value)?;
        Ok(fuel.made(mc, Value::VOID))
    }

    /// Parses a bytevector endianness indicator value into a boolean (`true` for big-endian `#t`,
    /// `false` for little-endian `#f`).
    fn big_endian(value: Value<'_>) -> Result<bool, Fault> {
        if value == Value::TRUE || value == Value::FALSE {
            Ok(value == Value::TRUE)
        } else {
            Err(Fault::WrongType)
        }
    }

    /// Parses a bytevector integer size and signedness descriptor, returning the byte width (1 to
    /// 8) and a boolean indicating whether the integer is signed.
    fn int_kind(value: Value<'_>) -> Result<(usize, bool), Fault> {
        let kind = value.as_fixnum().ok_or(Fault::WrongType)?;
        let size = kind.unsigned_abs() as usize;
        if !(1..=8).contains(&size) {
            return Err(Fault::OutOfRange);
        }
        Ok((size, kind < 0))
    }

    /// Validates that `value` is a fixnum in the range `0..=255`, returning `u8` on success,
    /// [`Fault::OutOfRange`] for any other exact integer, or [`Fault::WrongType`].
    pub(super) fn byte<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<u8, Fault> {
        let number = value.as_fixnum().ok_or_else(|| value.not_fixnum(mc))?;
        u8::try_from(number).map_err(|_| Fault::OutOfRange)
    }
}

/// Runs the operations of the area `vectors`.
pub(crate) struct VectorsArea;

impl VectorsArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc>(op: Intrinsic, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match op {
            Intrinsic::BytevectorCopy | Intrinsic::BytevectorLength | Intrinsic::BytevectorRef | Intrinsic::BytevectorSet | Intrinsic::IsBytevectorMutable | Intrinsic::MakeBytevector => Self::run_bytevector(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::ListToVector | Intrinsic::MakeVector | Intrinsic::MakeVectorOf | Intrinsic::VectorToList => Self::run_vector(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::VectorLength | Intrinsic::VectorSet | Intrinsic::IsBytevector | Intrinsic::IsVector | Intrinsic::VectorRef => Self::run_root(op, cx.mc, operands, &mut *cx.fuel),
            _ => Err(Fault::Malformed),
        }
    }

    /// Evaluates an intrinsic that makes or converts a vector on `operands`.
    #[inline(always)]
    fn run_vector<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::MakeVector => {
                let fill = match operands.count() {
                    1 => Value::small_fixnum(0),
                    2 => operands.get(1),
                    _ => return Err(Fault::Arity),
                };
                let len = operands.get(0).as_index()?;
                Fault::check_room(mc, ragwort_common_types::vector::Vectors::room(len))?;
                fuel.spend_work(mc, len as u64)?;
                fuel.made(mc, Vectors::new(mc).make(len, fill)?.value(mc))
            }
            Intrinsic::MakeVectorOf => {
                Fault::check_room(mc, ragwort_common_types::vector::Vectors::room(operands.count()))?;
                let vector = Vectors::new(mc).make(operands.count(), Value::VOID)?;
                let items = vector.items(mc);
                (0..operands.count()).for_each(|i| items.set(mc, i, operands.get(i)));
                fuel.made(mc, vector.value(mc))
            }
            Intrinsic::VectorToList => {
                let vector = EveryVector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let len = vector.len(mc);
                Fault::check_room(mc, ragwort_common_types::pair::Pairs::room(len))?;
                fuel.spend_work(mc, len as u64)?;
                let pairs = Pairs::new(mc);
                let mut list = Value::NULL;
                for i in (0..len).rev() {
                    list = pairs.cons(vector.get(mc, i)?.ok_or(Fault::Malformed)?, list)?.value(mc);
                }
                fuel.made(mc, list)
            }
            Intrinsic::ListToVector => {
                let pairs = Pairs::new(mc);
                let len = pairs.list_len(operands.get(0)).ok_or(Fault::WrongType)?;
                Fault::check_room(mc, ragwort_common_types::vector::Vectors::room(usize::try_from(len).unwrap_or(usize::MAX)))?;
                fuel.spend_work(mc, len)?;
                let vector = Vectors::new(mc).make(usize::try_from(len).map_err(|_| Fault::OutOfMemory)?, Value::VOID)?;
                let items = vector.items(mc);
                pairs.elements(operands.get(0)).enumerate().for_each(|(i, item)| items.set(mc, i, item));
                fuel.made(mc, vector.value(mc))
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Evaluates a bytevector intrinsic on `operands`.
    #[inline(always)]
    fn run_bytevector<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::MakeBytevector => {
                let fill = match operands.count() {
                    1 => 0,
                    2 => VectorsArea::byte(mc, operands.get(1))?,
                    _ => return Err(Fault::Arity),
                };
                let len = operands.get(0).as_index()?;
                Fault::check_room(mc, ragwort_common_types::bytevector::Bytevectors::room(len))?;
                fuel.made(mc, Bytevectors::new(mc).make(len, fill)?.value(mc))
            }
            Intrinsic::BytevectorCopy => {
                if !(1..=3).contains(&operands.count()) {
                    return Err(Fault::Arity);
                }
                let bytes = AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let (start, end) = operands.range(bytes.len(mc))?;
                Fault::check_room(mc, ragwort_common_types::bytevector::Bytevectors::room(end - start))?;
                fuel.spend_work(mc, (end - start) as u64)?;
                fuel.made(mc, Bytevectors::new(mc).from_slice(&bytes.bytes(mc, start, end))?.value(mc))
            }
            Intrinsic::IsBytevectorMutable => Value::boolean(AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?.is_mutable()),
            Intrinsic::BytevectorLength => {
                let len = AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?.len(mc);
                Value::fixnum(len as i64).expect("lengths are fixnums")
            }
            Intrinsic::BytevectorRef => {
                let bytes = AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let (big, (size, signed)) = (VectorsArea::big_endian(operands.get(2))?, VectorsArea::int_kind(operands.get(3))?);
                let number = bytes.get_uint(mc, operands.get(1).as_index()?, size).ok_or(Fault::OutOfRange)?;
                let unused = 64 - size as u32 * 8;
                let number = if big {
                    number.swap_bytes() >> unused
                } else {
                    number
                };
                let nums = Nums::new(mc);
                if signed {
                    let number = ((number << unused) as i64) >> unused;
                    match Value::fixnum(number) {
                        Some(value) => value,
                        None => fuel.made(mc, Ints(&nums).from_i64(number)?.value()),
                    }
                } else {
                    match i64::try_from(number).ok().and_then(Value::fixnum) {
                        Some(value) => value,
                        None => fuel.made(mc, Ints(&nums).from_u64(number)?.value()),
                    }
                }
            }
            Intrinsic::BytevectorSet => {
                let bytes = AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let nums = Nums::new(mc);
                let integer = nums.integer(operands.get(2)).ok_or(Fault::WrongType)?;
                let (big, (size, signed)) = (VectorsArea::big_endian(operands.get(3))?, VectorsArea::int_kind(operands.get(4))?);
                let unused = 64 - size as u32 * 8;
                let number = if signed {
                    Ints(&nums).to_i64(integer).filter(|&number| (number << unused) >> unused == number).map(|number| number as u64)
                } else {
                    Ints(&nums).to_u64(integer).filter(|&number| number <= u64::MAX >> unused)
                };
                let number = number.ok_or(Fault::OutOfRange)?;
                let AnyBytevector::Mutable(bytes) = bytes else { return Err(Fault::Immutable) };
                let number = if big {
                    (number << unused).swap_bytes()
                } else {
                    number
                };
                if !bytes.set_uint(mc, operands.get(1).as_index()?, size, number) {
                    return Err(Fault::OutOfRange);
                }
                Value::VOID
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::IsBytevector => Value::boolean(AnyBytevector::of(operands.get(0)).is_some()),
            Intrinsic::IsVector => Value::boolean(EveryVector::of(operands.get(0)).is_some()),
            // A vector in the arena is read and written inline. An external vector, whose elements are owned by the host, is handled by an out-of-line function.
            Intrinsic::VectorRef => match AnyVector::of(operands.get(0)) {
                Some(vector) => vector.get(mc, operands.get(1).as_index()?).ok_or(Fault::OutOfRange)?,
                None => VectorsArea::external_ref(mc, operands.get(0), operands.get(1), fuel)?,
            },
            Intrinsic::VectorLength => {
                let len = EveryVector::of(operands.get(0)).ok_or(Fault::WrongType)?.len(mc);
                Value::fixnum(len as i64).expect("lengths are fixnums")
            }
            Intrinsic::VectorSet => match AnyVector::of(operands.get(0)) {
                Some(AnyVector::Mutable(vector)) => {
                    let (items, position) = (vector.items(mc), operands.get(1).as_index()?);
                    if position >= items.len() {
                        return Err(Fault::OutOfRange);
                    }
                    items.set(mc, position, operands.get(2));
                    Value::VOID
                }
                Some(AnyVector::Immutable(_)) => return Err(Fault::Immutable),
                None => VectorsArea::external_set(mc, operands.get(0), operands.get(1), operands.get(2), fuel)?,
            },
            _ => return Err(Fault::Malformed),
        })
    }
}
