//! Vector and bytevector intrinsics.

use ragwort_types::bytevector::{AnyBytevector, Bytevectors};
use ragwort_types::gc::{Mutation, Value};
use ragwort_types::num::{Ints, Nums};
use ragwort_types::pair::Pairs;
use ragwort_types::vector::{AnyVector, EveryVector, ExternVector, Vectors};
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::Fault;

use ragwort_vm_core::kind::{Kind, Kinds};

use super::{Operands, Argument, Bounds, facts};

impl VectorsGroup {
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

/// The operations of the group `vectors`.
#[derive(ragwort_vm_core::Group)]
#[group(name = "vectors", number = 5, calls = VectorsGroup::dispatch)]
pub enum VectorsGroup {
    /// `(make-bytevector k [byte])`: allocates a mutable bytevector of length `k` initialized with
    /// `byte` (defaulting to 0).
    #[op("make-bytevector", ragwort_vm_core::frame::Shape::between(1, 2), TRUTHY)] MakeBytevector,
    /// `(bytevector-length bv)`: returns the length in bytes of bytevector `bv`.
    #[op("bytevector-length", 1, FOLD | TRUTHY)] BytevectorLength,
    /// `(bytevector-copy bv [start [end]])`: returns a new mutable bytevector with the bytes of `bv` in range `[start, end)`.
    /// It is the way to get bytes that can be written from a read-only bytevector, such as the result of `string->utf8` or 
    /// an immutable external bytevector.
    #[op("bytevector-copy", ragwort_vm_core::frame::Shape::between(1, 3), TRUTHY)] BytevectorCopy,
    /// `(bytevector-mutable? bv)`: returns `#t` if the bytes of bytevector `bv` can be written, and `#f` if `bv` is read-only:
    /// a literal, the result of `string->utf8`, or bytes that the host handed over as read-only.
    #[op("bytevector-mutable?", 1, FOLD)] IsBytevectorMutable,
    /// `(bytevector-int-ref bv k big kind)`: decodes an integer starting at byte offset `k` in
    /// bytevector `bv`; `big` specifies endianness (`#t` for big-endian, `#f` for little-endian), and
    /// `kind` indicates byte width (1 to 8), with negative values indicating signed integers and
    /// positive values indicating unsigned.
    #[op("bytevector-int-ref", 4, FOLD | TRUTHY | CHANGES)] BytevectorRef,
    /// `(bytevector-int-set! bv k n big kind)`: encodes exact integer `n` into mutable bytevector
    /// `bv` at byte offset `k` using the endianness `big` and byte-width/signedness format `kind`,
    /// returning `#<void>`.
    #[op("bytevector-int-set!", 5, TRUTHY)] BytevectorSet,
    /// `(make-vector k [fill])`: allocates a mutable vector of length `k` with each element
    /// initialized to `fill` (defaulting to `0`).
    #[op("make-vector", ragwort_vm_core::frame::Shape::between(1, 2), TRUTHY)] MakeVector,
    /// `(vector x ...)`: allocates and returns a mutable vector containing the argument elements `x ...`.
    #[op("vector", -1, DISCARD | TRUTHY)] MakeVectorOf,
    /// `(vector-length v)`: returns the number of elements in vector `v`.
    #[op("vector-length", 1, FOLD | TRUTHY)] VectorLength,
    /// `(vector-set! v k x)`: mutates index `k` of vector `v` to hold `x`, returning `#<void>`.
    #[op("vector-set!", 3, TRUTHY)] VectorSet,
    /// `(vector->list v)`: constructs and returns a newly allocated list containing the elements
    /// of vector `v`.
    #[op("vector->list", 1, TRUTHY)] VectorToList,
    /// `(list->vector xs)`: allocates and returns a mutable vector populated with the elements of
    /// proper list `xs`.
    #[op("list->vector", 1, TRUTHY)] ListToVector,
    /// `(bytevector? x)`: returns `#t` if `x` is a bytevector, and `#f` otherwise.
    #[op("bytevector?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Bytevector))] IsBytevector,
    /// `(vector? x)`: returns `#t` if `x` is a vector, and `#f` otherwise.
    #[op("vector?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Vector))] IsVector,
    /// `(vector-ref v k)`: returns the element at zero-based index `k` in vector `v`.
    #[op("vector-ref", 2, FOLD | CHANGES, needs_first = Kinds::of(Kind::Vector).or(Kinds::of(Kind::External)))] VectorRef,
}

impl VectorsGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match self {
            VectorsGroup::BytevectorCopy | VectorsGroup::BytevectorLength | VectorsGroup::BytevectorRef | VectorsGroup::BytevectorSet | VectorsGroup::IsBytevectorMutable | VectorsGroup::MakeBytevector => self.run_bytevector(cx.mc, operands, &mut *cx.fuel),
            VectorsGroup::ListToVector | VectorsGroup::MakeVector | VectorsGroup::MakeVectorOf | VectorsGroup::VectorToList => self.run_vector(cx.mc, operands, &mut *cx.fuel),
            VectorsGroup::VectorLength | VectorsGroup::VectorSet | VectorsGroup::IsBytevector | VectorsGroup::IsVector | VectorsGroup::VectorRef => self.run_root(cx.mc, operands, &mut *cx.fuel),
        }
    }

    /// Evaluates an intrinsic that makes or converts a vector on `operands`.
    #[inline(always)]
    fn run_vector<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            VectorsGroup::MakeVector => {
                let fill = match operands.count() {
                    1 => Value::small_fixnum(0),
                    2 => operands.get(1),
                    _ => return Err(Fault::Arity),
                };
                let len = operands.get(0).as_index()?;
                Fault::check_room(mc, ragwort_types::vector::Vectors::room(len))?;
                fuel.spend_work(mc, len as u64)?;
                fuel.made(mc, Vectors::new(mc).make(len, fill)?.value(mc))
            }
            VectorsGroup::MakeVectorOf => {
                Fault::check_room(mc, ragwort_types::vector::Vectors::room(operands.count()))?;
                let vector = Vectors::new(mc).make(operands.count(), Value::VOID)?;
                let items = vector.items(mc);
                (0..operands.count()).for_each(|i| items.set(mc, i, operands.get(i)));
                fuel.made(mc, vector.value(mc))
            }
            VectorsGroup::VectorToList => {
                let vector = EveryVector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let len = vector.len(mc);
                Fault::check_room(mc, ragwort_types::pair::Pairs::room(len))?;
                fuel.spend_work(mc, len as u64)?;
                let pairs = Pairs::new(mc);
                let mut list = Value::NULL;
                for i in (0..len).rev() {
                    list = pairs.cons(vector.get(mc, i)?.ok_or(Fault::Malformed)?, list)?.value(mc);
                }
                fuel.made(mc, list)
            }
            VectorsGroup::ListToVector => {
                let pairs = Pairs::new(mc);
                let len = pairs.list_len(operands.get(0)).ok_or(Fault::WrongType)?;
                Fault::check_room(mc, ragwort_types::vector::Vectors::room(usize::try_from(len).unwrap_or(usize::MAX)))?;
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
    fn run_bytevector<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            VectorsGroup::MakeBytevector => {
                let fill = match operands.count() {
                    1 => 0,
                    2 => VectorsGroup::byte(mc, operands.get(1))?,
                    _ => return Err(Fault::Arity),
                };
                let len = operands.get(0).as_index()?;
                Fault::check_room(mc, ragwort_types::bytevector::Bytevectors::room(len))?;
                fuel.made(mc, Bytevectors::new(mc).make(len, fill)?.value(mc))
            }
            VectorsGroup::BytevectorCopy => {
                if !(1..=3).contains(&operands.count()) {
                    return Err(Fault::Arity);
                }
                let bytes = AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let (start, end) = operands.range(bytes.len(mc))?;
                Fault::check_room(mc, ragwort_types::bytevector::Bytevectors::room(end - start))?;
                fuel.spend_work(mc, (end - start) as u64)?;
                fuel.made(mc, Bytevectors::new(mc).from_slice(&bytes.bytes(mc, start, end))?.value(mc))
            }
            VectorsGroup::IsBytevectorMutable => Value::boolean(AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?.is_mutable()),
            VectorsGroup::BytevectorLength => {
                let len = AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?.len(mc);
                Value::fixnum(len as i64).expect("lengths are fixnums")
            }
            VectorsGroup::BytevectorRef => {
                let bytes = AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let (big, (size, signed)) = (VectorsGroup::big_endian(operands.get(2))?, VectorsGroup::int_kind(operands.get(3))?);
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
            VectorsGroup::BytevectorSet => {
                let bytes = AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let nums = Nums::new(mc);
                let integer = nums.integer(operands.get(2)).ok_or(Fault::WrongType)?;
                let (big, (size, signed)) = (VectorsGroup::big_endian(operands.get(3))?, VectorsGroup::int_kind(operands.get(4))?);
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
    fn run_root<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            VectorsGroup::IsBytevector => Value::boolean(AnyBytevector::of(operands.get(0)).is_some()),
            VectorsGroup::IsVector => Value::boolean(EveryVector::of(operands.get(0)).is_some()),
            // A vector in the arena is read and written inline. An external vector, whose elements are owned by the host, is handled by an out-of-line function.
            VectorsGroup::VectorRef => match AnyVector::of(operands.get(0)) {
                Some(vector) => vector.get(mc, operands.get(1).as_index()?).ok_or(Fault::OutOfRange)?,
                None => VectorsGroup::external_ref(mc, operands.get(0), operands.get(1), fuel)?,
            },
            VectorsGroup::VectorLength => {
                let len = EveryVector::of(operands.get(0)).ok_or(Fault::WrongType)?.len(mc);
                Value::fixnum(len as i64).expect("lengths are fixnums")
            }
            VectorsGroup::VectorSet => match AnyVector::of(operands.get(0)) {
                Some(AnyVector::Mutable(vector)) => {
                    let (items, position) = (vector.items(mc), operands.get(1).as_index()?);
                    if position >= items.len() {
                        return Err(Fault::OutOfRange);
                    }
                    items.set(mc, position, operands.get(2));
                    Value::VOID
                }
                Some(AnyVector::Immutable(_)) => return Err(Fault::Immutable),
                None => VectorsGroup::external_set(mc, operands.get(0), operands.get(1), operands.get(2), fuel)?,
            },
            _ => return Err(Fault::Malformed),
        })
    }
}
