//! The rules of core intrinsics. See [`crate::simplify`].

use ragwort_types::gc::Value;

use crate::CoreIntrinsic;
use crate::simplify::{Callee, Known, Rewrite, Simplify};

impl Simplify<'_, '_> {
    /// Returns whether argument `index` is a call of `maker`, or a variable bound to one.
    fn made_by(&self, index: usize, maker: CoreIntrinsic) -> bool {
        matches!(self.arg(index), Known::Made { callee: Callee::Core(made), .. } if made == maker)
    }
}

impl CoreIntrinsic {
    /// `(car (cons x y))` is `x`.
    pub(super) fn car<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        if !call.made_by(0, CoreIntrinsic::Cons) {
            return None;
        }
        let mut rewrite = Rewrite::new();
        rewrite.part(0, 0);
        Some(rewrite)
    }

    /// `(cdr (cons x y))` is `y`.
    pub(super) fn cdr<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        if !call.made_by(0, CoreIntrinsic::Cons) {
            return None;
        }
        let mut rewrite = Rewrite::new();
        rewrite.part(0, 1);
        Some(rewrite)
    }

    /// `(unbox (box x))` is `x`.
    pub(super) fn unbox<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        if !call.made_by(0, CoreIntrinsic::MakeBox) {
            return None;
        }
        let mut rewrite = Rewrite::new();
        rewrite.part(0, 0);
        Some(rewrite)
    }

    /// `(void e ...)` is `#<void>` once its arguments have run.
    pub(super) fn void<'gc>(_: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        Some(Rewrite::to_constant(Value::VOID))
    }

    /// A comparison with a value that one type predicate accepts alone is that test: `(eq? x '())` is `(null? x)`, which loads no
    /// constant. A comparison with `#f` stays: `not` also accepts `#nil` and `#none`.
    pub(super) fn same<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        if call.len() != 2 {
            return None;
        }
        for (constant, other) in [(1, 0), (0, 1)] {
            if let Some(predicate) = call.constant(constant).and_then(CoreIntrinsic::predicate_of) {
                let mut rewrite = Rewrite::new();
                let tested = rewrite.arg(other);
                rewrite.call(Callee::Core(predicate), &[tested]);
                return Some(rewrite);
            }
        }
        None
    }
}
