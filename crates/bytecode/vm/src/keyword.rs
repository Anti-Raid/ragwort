//! Implements keyword procedures, which `lambda` forms with keyword parameters create. A keyword procedure is a [`KeywordProcedure`] object that wraps two procedures:
//!
//! - The `core` procedure takes one argument for each accepted keyword, sorted lexicographically by keyword name, followed by the positional arguments. An optional keyword that the call omits is passed as [`Value::UNSUPPLIED`].
//! - The `plain` procedure is called when the call supplies no keywords. It is `#f` if at least one keyword is required.
//!
//! The `keyword-apply` procedure binds the keyword arguments that a call supplies to the parameters of the core procedure.


use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Keyword;

pub use ragwort_common_core::keyword::Keywords;

use crate::Fault;
use crate::passed::Passed;
use crate::frame::Shape;
use crate::outer::Then;
use crate::objects::{BytecodeFields, Closure, ClosureFields, Condition, KeywordProcedure, KeywordProcedureFields};
use crate::report::Failure;

/// Calls of keyword procedures, and `keyword-apply`: `KeywordCalls(mc).apply(callee, kws, vals, args)`.
#[derive(Clone, Copy)]
pub(crate) struct KeywordCalls<'m, 'gc>(pub(crate) &'m Mutation<'gc>);

impl<'gc> KeywordCalls<'_, 'gc> {
    /// Dispatches a call to keyword procedure `callee` when no keyword arguments are supplied, passing positional `args`.
    pub(crate) fn positional(self, callee: Gc<'gc, KeywordProcedure>, args: Passed<'gc>) -> Result<Then<'gc>, Fault> {
        let mc = self.0;
        match callee.plain(mc) {
            Value::FALSE => self.apply(Value::object(mc, callee), Value::NULL, Value::NULL, args),
            plain => match self.untaken(plain, 0, args) {
                Some(given) => self.refuse(callee, given),
                None => Ok(Then::Call(plain, args)),
            },
        }
    }

    /// Returns the number of values in `args` if closure `procedure` does not take that number of arguments after `leading` others. Returns `None` if it takes them, and for arguments that cannot be counted, which the call itself then reports.
    fn untaken(self, procedure: Value<'gc>, leading: u64, args: Passed<'gc>) -> Option<u64> {
        let mc = self.0;
        let shape = Shape::of(procedure.downcast::<Closure>(mc)?.code(mc)?.arity(mc));
        args.len(mc).filter(|&given| !shape.takes(leading + given))
    }

    /// Raises the arity error of a call that passes `given` positional arguments to keyword procedure `callee`.
    ///
    /// The error names the keyword procedure and counts the positional arguments only. The closure that would run for the call has another name or none, and the core closure also takes the keyword values as arguments.
    fn refuse(self, callee: Gc<'gc, KeywordProcedure>, given: u64) -> Result<Then<'gc>, Fault> {
        let mc = self.0;
        let pairs = Pairs::new(mc);
        let given = i64::try_from(given).ok().and_then(Value::fixnum).unwrap_or(Value::VOID);
        let irritants = pairs.cons(Value::object(mc, callee), pairs.cons(given, Value::NULL)?.value(mc))?.value(mc);
        Ok(Then::Raise(self.condition(Fault::Arity, Value::VOID, irritants)?))
    }

    /// Implements `(keyword-apply f kws vals arg ...)`: invokes `callee` with keyword arguments `kws` (which must be sorted and distinct) and corresponding values `vals`, followed by positional arguments `args`. Raises a keyword fault if an unexpected keyword is supplied or if a required keyword is missing.
    pub(crate) fn apply(self, callee: Value<'gc>, kws: Value<'gc>, vals: Value<'gc>, args: Passed<'gc>) -> Result<Then<'gc>, Fault> {
        let mc = self.0;
        let pairs = Pairs::new(mc);
        let mut given = Vec::new();
        for (kw, val) in pairs.elements(kws).zip(pairs.elements(vals)) {
            let kw = Keyword::of(kw).ok_or(Fault::WrongType)?;
            if given.last().is_some_and(|&(last, _)| Keywords(mc).order(last, kw).is_ge()) {
                return self.raise("keywords must be sorted and distinct", kw.value(mc));
            }
            given.push((kw, val));
        }
        if pairs.list_len(kws) != Some(given.len() as u64) || pairs.list_len(vals) != Some(given.len() as u64) {
            return Err(Fault::WrongType);
        }
        let Some(callee) = callee.downcast::<KeywordProcedure>(mc) else {
            return match given.first() {
                Some(&(kw, _)) => self.raise("procedure takes no keywords", kw.value(mc)),
                None => Ok(Then::Call(callee, args)),
            };
        };
        let accepted: Vec<Keyword<'gc>> = pairs.elements(callee.keywords(mc)).map(Keyword::of).collect::<Option<_>>().ok_or(Fault::Malformed)?;
        // Report unknown keywords before missing required ones, as an unexpected keyword often indicates a misspelled parameter name.
        if let Some(&(kw, _)) = given.iter().find(|(kw, _)| !accepted.contains(kw)) {
            return self.raise("procedure doesn't take keyword", kw.value(mc));
        }
        let required: Vec<_> = pairs.elements(callee.required(mc)).collect();
        let mut given = given.into_iter().peekable();
        let mut values = Vec::with_capacity(accepted.len());
        for accepted in accepted {
            match given.next_if(|&(kw, _)| kw == accepted) {
                Some((_, val)) => values.push(val),
                None if required.contains(&accepted.value(mc)) => return self.raise("missing required keyword", accepted.value(mc)),
                None => values.push(Value::UNSUPPLIED),
            }
        }
        if let Some(given) = self.untaken(callee.core(mc), values.len() as u64, args) {
            return self.refuse(callee, given);
        }
        let list = pairs.list_with_tail(values, args.to_list(mc)?)?;
        Ok(Then::Call(callee.core(mc), Passed::list(list)))
    }

    fn raise(self, message: &str, kw: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let mc = self.0;
        let message = string::from_str(&Strings::new(mc), message)?.value();
        let irritants = Pairs::new(mc).cons(kw, Value::NULL)?.value(mc);
        Ok(Then::Raise(self.condition(Fault::Keyword, message, irritants)?))
    }

    /// Constructs a Scheme `Condition` object representing `fault`, with the specified message and
    /// irritants.
    fn condition(self, fault: Fault, message: Value<'gc>, irritants: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        Ok(Value::object(mc, Condition::new(mc, mc.frozen(Failure { fault, operation: None })?, message, irritants, Value::FALSE)?))
    }
}
