//! Optimizes intrinsic calls in cp0: folds calls with constant arguments, applies cp0's rules for intrinsics, and joins
//! the constant parts of an interpolated string.

use super::*;

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    pub(super) fn opt_intrinsic(&mut self, prim: Prim, mut args: Vec<Id<'d>>) -> Id<'d> {
        if !self.passes.intersects(Cp0Passes::FOLD | Cp0Passes::REWRITE | Cp0Passes::FACTS) {
            return self.plain_intrinsic(prim, args);
        }
        if prim == Prim::Request(Request::Receive) && self.passes.contains(Cp0Passes::REWRITE) {
            return self.receive(args);
        }
        if !matches!(prim, Prim::Intrinsic(_) | Prim::Values) {
            return self.plain_intrinsic(prim, args);
        }
        // Hoists leading `Seq` effects and `Let` bindings out of the first argument (which evaluates first):
        // `(f (seq e x) y ...) -> (seq e (f x y ...))`, exposing `x` directly to peephole rules.
        // Because let-bound variables are globally unique, later arguments cannot capture them:
        // e.g. `(car (let ((x (f))) (cons x 1))) -> (let ((x (f))) x)`.
        let mut wraps = Vec::new();
        if let Some(first) = args.first_mut() {
            *first = self.peel(*first, &mut wraps);
        }
        // `values` gives as many values as it has arguments. An intrinsic gives one.
        let made = if let Prim::Intrinsic(intrinsic) = prim {
            let made = self.rules(prim, intrinsic, args);
            self.single(made)
        } else {
            self.make(prim, args)
        };
        self.rewrap(wraps, made)
    }

    /// Builds the call of `prim` with `args` without rewriting it.
    pub(super) fn plain_intrinsic(&mut self, prim: Prim, args: Vec<Id<'d>>) -> Id<'d> {
        if let (Prim::Slot(SlotOp::Store, slot), &[stored]) = (prim, args.as_slice()) {
            self.stored(slot, stored);
        }
        let args = self.out.list(args);
        self.ran(prim);
        self.out.add(Node::Intrinsic(prim, args))
    }

    /// Returns `expr` for the place of an intrinsic call that gives one value. A rule can put one of the call's arguments there,
    /// such as `x` for `(car (cons x y))`. An argument is checked to be one value where it is written, and the place of the
    /// call may take any number, such as tail position. So an expression that can give another number keeps its check, as
    /// `(values expr)`.
    pub(super) fn single(&mut self, expr: Id<'d>) -> Id<'d> {
        // Nearly every result is an intrinsic call or a constant.
        if let Node::Quote(_) | Node::Ref(_) = self.out[expr] {
            return expr;
        }
        if let Node::Intrinsic(prim, _) = self.out[expr]
            && prim != Prim::Values
            && !prim.calls()
        {
            return expr;
        }
        let mut ends = vec![expr];
        while let Some(end) = ends.pop() {
            match self.out[end] {
                Node::Quote(_) | Node::Ref(_) | Node::Lambda(_) | Node::Set(..) => {}
                Node::Intrinsic(Prim::Values, values) if self.out[values].len() == 1 => {}
                Node::Intrinsic(prim, _) if prim != Prim::Values && !prim.calls() => {}
                Node::Seq(_, inner) | Node::Let(_, inner) => ends.push(inner),
                Node::If(_, consequent, other) => ends.extend([consequent, other]),
                _ => return self.make(Prim::Values, vec![expr]),
            }
        }
        expr
    }

    pub(super) fn make(&mut self, prim: Prim, args: Vec<Id<'d>>) -> Id<'d> {
        let args = self.out.list(args);
        self.out.add(Node::Intrinsic(prim, args))
    }

    /// Folds adjacent compile-time-printable parts of `string-interpolate` (see [`Cp0::joins`]).
    /// Returns a single string constant if all parts fold, a shortened call if any run folded, or `None` if unchanged.
    pub(super) fn interpolated(&mut self, args: &[Id<'d>]) -> Option<Id<'d>> {
        let (&first, parts) = args.split_first()?;
        let Node::Quote(printer) = self.out[first] else { return None };
        let mut kept = vec![first];
        let mut run = Vec::new();
        let mut changed = false;
        for &part in parts {
            if self.joins(printer, part) {
                run.push(part);
            } else {
                changed |= self.join_run(printer, &mut run, &mut kept);
                kept.push(part);
            }
        }
        changed |= self.join_run(printer, &mut run, &mut kept);
        if !changed {
            return None;
        }
        if let [only] = kept[1..]
            && self.is_string_constant(only)
        {
            return Some(only);
        }
        Some(self.make(Prim::Intrinsic(Intrinsic::StringInterpolate), kept))
    }

    /// Folds `run` into a single constant string and appends to `kept`, returning `true` if folded (a lone string stays unchanged).
    pub(super) fn join_run(&mut self, printer: Value<'gc>, run: &mut Vec<Id<'d>>, kept: &mut Vec<Id<'d>>) -> bool {
        let parts = std::mem::take(run);
        if parts.is_empty() || matches!(parts[..], [only] if self.is_string_constant(only)) {
            kept.extend(parts);
            return false;
        }
        let mut values = vec![printer];
        for &part in &parts {
            if let Node::Quote(value) = self.out[part] {
                values.push(value);
            }
        }
        // A part whose text is too long to make within the fuel is left for run time.
        let mut fold = Fold::begin(self.mc);
        let ran = Intrinsic::StringInterpolate.run_outside::<ragwort_common_intrinsics::CommonBackend>(self.mc, &values, &mut fold.fuel);
        fold.end(self.mc);
        match ran {
            Ok(joined) => {
                let joined = self.quote(joined);
                kept.push(joined);
                true
            }
            Err(_) => {
                kept.extend(parts);
                false
            }
        }
    }

    /// Returns `true` if `part` can be formatted at compile time: strings always; immutable atomic
    /// literals only when `printer` is explicit (`#f` uses the runtime arena printer).
    pub(super) fn joins(&self, printer: Value<'gc>, part: Id<'d>) -> bool {
        let Node::Quote(value) = self.out[part] else { return false };
        if Strings::new(self.mc).string(value).is_some() {
            return true;
        }
        !printer.is_false()
            && (value.as_char().is_some()
                || value == Value::TRUE
                || value == Value::FALSE
                || Symbol::of(value).is_some()
                || Keyword::of(value).is_some()
                || Nums::new(self.mc).number(value).is_some())
    }

    /// Returns whether node `id` is a constant string.
    pub(super) fn is_string_constant(&self, id: Id<'d>) -> bool {
        matches!(self.out[id], Node::Quote(value) if Strings::new(self.mc).string(value).is_some())
    }

    pub(super) fn truth(&mut self, truthy: bool) -> Id<'d> {
        let boolean = if truthy {
            Value::TRUE
        } else {
            Value::FALSE
        };
        self.quote(boolean)
    }

    pub(super) fn rules(&mut self, prim: Prim, intrinsic: Intrinsic, mut args: Vec<Id<'d>>) -> Id<'d> {
        // Joins the constant parts of an interpolated string at compile time.
        let (rewrites, facts) = (self.passes.contains(Cp0Passes::REWRITE), self.passes.contains(Cp0Passes::FACTS));
        if intrinsic == Intrinsic::StringInterpolate
            && self.passes.contains(Cp0Passes::FOLD)
            && let Some(joined) = self.interpolated(&args)
        {
            return joined;
        }

        // Rule 1: the intrinsic's own rule (see `ragwort_common_intrinsics::simplify`), or folding a call with constant arguments.
        args = match self.simplified(intrinsic, args) {
            Ok(made) => return made,
            Err(args) => args,
        };

        // A type predicate that a pair's kind decides sees a variable known to hold a pair as its `cons`, which rule 5 folds.
        if facts
            && args.len() == 1
            && intrinsic.test().is_some_and(|test| test.decides(Kind::Pair).is_some())
            && let Node::Ref(var) = self.out[args[0]]
            && let Some(&[head, tail]) = self.known_pairs.get(&var)
        {
            let parts = [self.out.add(head), self.out.add(tail)];
            args[0] = self.make(Prim::Intrinsic(Intrinsic::Cons), parts.to_vec());
        }

        // Rule 4: Simplifies `not` on statically truthy expressions or known truthy variables: `(not <truthy>) -> (seq <truthy> #f)`.
        if intrinsic == Intrinsic::Not && args.len() == 1 {
            if facts
                && let Node::Ref(var) = self.out[args[0]]
                && self.truthy_vars.contains(&var)
            {
                return self.truth(false);
            }
            if facts
                && let Node::Ref(var) = self.out[args[0]]
                && self.falsy_vars.contains(&var)
            {
                return self.truth(true);
            }
            if rewrites && self.out.is_always_truthy(args[0]) {
                let falsy = self.truth(false);
                return self.seq(args[0], falsy);
            }
        }

        // Rule 5: Folds type predicates applied to known dominating variables, or to a new object whose kind the maker declares.
        if let Some(test) = intrinsic.test()
            && args.len() == 1
        {
            if facts && let Some(known) = self.of_kind(intrinsic, args[0]) {
                return self.truth(known);
            }
            match self.out[args[0]] {
                _ if !rewrites => {}
                Node::Intrinsic(maker, made) if let Some(passes) = maker.makes().and_then(|kind| test.decides(kind)) => {
                    let res = self.truth(passes);
                    // A maker that can fail on its arguments still runs.
                    if maker.is_discardable() {
                        return self.seq_all(self.out[made].to_vec(), res);
                    }
                    return self.seq(args[0], res);
                }
                // A lambda makes a closure: a procedure, and nothing narrower such as a continuation.
                Node::Lambda(_) => return self.truth(Intrinsic::IsProcedure.implies(intrinsic)),
                _ => {
                    if let Some((_, made)) = self.out.made_struct(self.mc, args[0])
                        && let Some(passes) = test.decides(Kind::Struct)
                    {
                        let res = self.truth(passes);
                        return self.seq_all(self.out[made][1..].to_vec(), res);
                    }
                }
            }
        }

        // Rule 6: `(eq? x x)` is true for a variable that nothing assigns. The rule of `eq?` turns a comparison with `'()`, `#nil`
        // or `#none` into a type test.
        if rewrites
            && matches!(intrinsic, Intrinsic::Eq | Intrinsic::Eqv | Intrinsic::Equal)
            && args.len() == 2
            && let (Node::Ref(left), Node::Ref(right)) = (self.out[args[0]], self.out[args[1]])
            && left == right
            && !self.assigned.contains(&left)
        {
            return self.truth(true);
        }

        // Rule 6b: Fold reads on statically known frozen tables (see `Cp0::frozen_rules`).
        if facts && let Some(made) = self.frozen_rules(intrinsic, &args) {
            return made;
        }

        // Rule 7: Struct optimizations: folds type tests or field accessors using known struct type information and constructor values.
        if facts && let Some(made) = self.struct_rules(intrinsic, &args) {
            return made;
        }
        if facts
            && matches!(intrinsic, Intrinsic::StructRef | Intrinsic::StructSet)
            && let Some(subject) = self.subject(args[0])
            && let Some(kind) = self.struct_type(args[1])
        {
            self.learn(subject, kind, true);
        }
        // Rule 8: Lower constant-key table literals to `(make-shaped-table shape val ...)` (see `ragwort_common_types::table::Shape`).
        if rewrites
            && intrinsic == Intrinsic::MakeTableOf
            && let Some(shape) = self.shape_of(&args)
        {
            let shape = self.quote(shape);
            let mut shaped = vec![shape];
            shaped.extend(args.iter().skip(1).step_by(2));
            return self.make(Prim::Intrinsic(Intrinsic::MakeShapedTable), shaped);
        }
        // Rule 9: Make the new table of `(table-freeze-keys! (make-shaped-table shape val ...) 'key ...)` with a shape that has the read-only keys.
        if rewrites
            && intrinsic == Intrinsic::TableFreezeKeys
            && let Some(shaped) = self.locked_literal(&args)
        {
            return self.make(Prim::Intrinsic(Intrinsic::MakeShapedTable), shaped);
        }
        // Rule 10: Make the new table of `(table-seal! (make-shaped-table shape val ...))` with the shape of sealed tables, and of `table-strict!` too.
        if rewrites
            && let Some(shaped) = self.ruled_literal(intrinsic, &args)
        {
            return self.make(Prim::Intrinsic(Intrinsic::MakeShapedTable), shaped);
        }
        self.make(prim, args)
    }
}
