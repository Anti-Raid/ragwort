//! The library procedure that an error blames for a failed intrinsic. See [`Intrinsic::procedure`].

use std::borrow::Cow;

use ragwort_common_types::gc::Value;

use crate::{Intrinsic, VectorsArea};

impl Intrinsic {
    /// Returns the name of the procedure that calls this intrinsic with `args`, and how many of `args` are arguments of the procedure, if an error should blame the procedure. Returns `None` for
    /// an intrinsic whose procedure has the same name, or that no single procedure stands for.
    ///
    /// Several intrinsics can make up one procedure, and one intrinsic can make up several. A script knows only the procedures.
    pub fn procedure(self, args: &[Value<'_>]) -> Option<(Cow<'static, str>, usize)> {
        let name = match self {
            Intrinsic::SyntaxWithProperty => "syntax-property",
            Intrinsic::TableFreezeKeys => "table-freeze!",
            Intrinsic::IsTableKeyFrozen => "table-frozen?",
            // The last two arguments say which procedure it is.
            Intrinsic::BytevectorRef | Intrinsic::BytevectorSet => {
                let (&[big, kind], own) = args.split_last_chunk::<2>().map(|(own, last)| (last, own))?;
                let (big, (size, signed)) = (VectorsArea::big_endian(big).ok()?, VectorsArea::int_kind(kind).ok()?);
                if !matches!(size, 1 | 2 | 4 | 8) {
                    return None;
                }
                let sign = if signed {
                    's'
                } else {
                    'u'
                };
                let order = if size == 1 {
                    ""
                } else if big {
                    "be"
                } else {
                    "le"
                };
                let verb = if self == Intrinsic::BytevectorRef {
                    "ref"
                } else {
                    "set!"
                };
                return Some((format!("bytevector-{sign}{}{order}-{verb}", size * 8).into(), own.len()));
            }
            _ => return None,
        };
        Some((name.into(), args.len()))
    }
}
