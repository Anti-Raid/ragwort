//! Binding call arguments to a closure's parameters.

use super::*;

/// Binds call arguments to the parameters of the closure in a frame.
pub(crate) trait Bind<'gc> {
    fn bind(self, mc: &Mutation<'gc>, arity: i64, argc: u8, rest: Value<'gc>, fuel: &mut Fuel) -> Result<(), Fault>;
    fn bind_clause(self, mc: &Mutation<'gc>, clauses: &Clauses, argc: u8, rest: Value<'gc>, fuel: &mut Fuel) -> Result<u32, Fault>;
    fn bind_slow(self, mc: &Mutation<'gc>, arity: i64, argc: u8, rest: Value<'gc>) -> Result<(), Fault>;
    fn bind_spread(self, mc: &Mutation<'gc>, shape: Shape, argc: u8, rest: Value<'gc>) -> Result<(), Fault>;
}

impl<'gc> Bind<'gc> for Frame<'_, 'gc> {
    /// Binds `argc` register arguments starting at `ARGS` followed by elements of `rest` to match `arity`.
    /// If allocating the rest list triggers a GC step threshold, the run will pause at the next call or
    /// jump.
    #[inline(always)]
    fn bind(self, mc: &Mutation<'gc>, arity: i64, argc: u8, rest: Value<'gc>, fuel: &mut Fuel) -> Result<(), Fault> {
        if arity == i64::from(argc) && argc <= MAX_PARAMS && rest == Value::NULL {
            return Ok(());
        }
        self.bind_slow(mc, arity, argc, rest)?;
        if mc.step_due() {
            fuel.pause();
        }
        Ok(())
    }

    /// Binds the arguments for the first of `clauses` that takes them, and returns the instruction where that clause starts.
    #[inline(always)]
    fn bind_clause(self, mc: &Mutation<'gc>, clauses: &Clauses, argc: u8, rest: Value<'gc>, fuel: &mut Fuel) -> Result<u32, Fault> {
        let given = if rest == Value::NULL {
            u64::from(argc)
        } else {
            Pairs::new(mc).list_len(rest).ok_or(Fault::ImproperList)? + u64::from(argc)
        };
        let clause = clauses.of_count(given).ok_or(Fault::Arity)?;
        self.bind(mc, clause.arity, argc, rest, fuel)?;
        Ok(clause.pc)
    }

    #[inline(never)]
    fn bind_slow(self, mc: &Mutation<'gc>, arity: i64, mut argc: u8, mut rest: Value<'gc>) -> Result<(), Fault> {
        if arity == Shape::NONE {
            return Err(Fault::Arity);
        }
        let shape = Shape::of(arity);
        if shape.slots() > u64::from(MAX_PARAMS) {
            return self.bind_spread(mc, shape, argc, rest);
        }
        let (required, fixed) = shape.counts()?;
        while argc < fixed {
            let item = match Pair::of(rest) {
                Some(pair) => {
                    rest = pair.tail(mc);
                    pair.head(mc)
                }
                None if rest != Value::NULL => return Err(Fault::ImproperList),
                None if argc < required => return Err(Fault::Arity),
                None => Value::UNSUPPLIED,
            };
            self.set(ARGS + argc, item);
            argc += 1;
        }
        if !shape.rest {
            return if argc > fixed || Pair::of(rest).is_some() {
                Err(Fault::Arity)
            } else if rest != Value::NULL {
                Err(Fault::ImproperList)
            } else {
                Ok(())
            };
        }
        // The remaining arguments become the tail of the rest parameter, so they must form a proper list. A pair stores whether it starts a proper list, so this check does not walk the list.
        let pairs = Pairs::new(mc);
        if !pairs.is_list(rest) {
            return Err(Fault::ImproperList);
        }
        for i in (fixed..argc).rev() {
            rest = pairs.cons(self.get(ARGS + i), rest)?.value(mc);
        }
        self.set(ARGS + fixed, rest);
        Ok(())
    }

    /// Binds arguments for procedures with more parameters than `MAX_PARAMS`: places the first
    /// `MAX_PARAMS - 1` arguments into registers and collects remaining arguments into a rest list in
    /// the final register.
    #[inline(never)]
    fn bind_spread(self, mc: &Mutation<'gc>, shape: Shape, mut argc: u8, mut rest: Value<'gc>) -> Result<(), Fault> {
        // Procedures with optional parameters are constrained by the compiler to fit within `MAX_PARAMS`, so
        // optional parameters here indicate malformed bytecode.
        if shape.optional > 0 {
            return Err(Fault::Malformed);
        }
        let (variadic, slots) = (shape.rest, shape.slots());
        let keep = MAX_PARAMS - 1;
        while argc < keep {
            let fault = if rest == Value::NULL {
                Fault::Arity
            } else {
                Fault::ImproperList
            };
            let pair = Pair::of(rest).ok_or(fault)?;
            self.set(ARGS + argc, pair.head(mc));
            (rest, argc) = (pair.tail(mc), argc + 1);
        }
        // The count is checked before the list is built, so a refused call leaves the arguments as they were.
        let pairs = Pairs::new(mc);
        let count = pairs.list_len(rest).ok_or(Fault::ImproperList)? + u64::from(argc - keep);
        let required = slots - u64::from(variadic) - u64::from(keep);
        if count < required || (!variadic && count > required) {
            return Err(Fault::Arity);
        }
        for i in (keep..argc).rev() {
            rest = pairs.cons(self.get(ARGS + i), rest)?.value(mc);
        }
        self.set(ARGS + keep, rest);
        Ok(())
    }
}
