//! Prints L5 as text, for tests and debugging.

use super::*;

impl fmt::Display for Val {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "v{}", self.0)
    }
}

impl fmt::Display for Block {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "b{}", self.0)
    }
}

pub struct Vals<'a>(pub &'a [Val]);

impl fmt::Display for Vals<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, value) in self.0.iter().enumerate() {
            let separator = if i == 0 {
                ""
            } else {
                " "
            };
            write!(formatter, "{}{value}", separator)?;
        }
        Ok(())
    }
}

pub struct Constant<'a, 'gc>(pub &'a Value<'gc>);

impl fmt::Display for Constant<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let value = *self.0;
        if let Some(number) = value.as_fixnum() {
            return write!(formatter, "{number}");
        }
        let name = [
            (Value::TRUE, "#t"),
            (Value::FALSE, "#f"),
            (Value::NIL, "#nil"),
            (Value::NONE, "#none"),
            (Value::NULL, "()"),
            (Value::VOID, "#<void>"),
            (Value::UNDEFINED, "#<undefined>"),
            (Value::UNSUPPLIED, "#<unsupplied>"),
        ];
        formatter.write_str(name.iter().find(|(constant, _)| *constant == value).map_or("#<object>", |(_, name)| name))
    }
}

pub struct PrimName(pub Prim);

impl fmt::Display for PrimName {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Prim::Intrinsic(intrinsic) => formatter.write_str(intrinsic.name()),
            Prim::Request(request) => formatter.write_str(request.name()),
            Prim::Machine(op) => formatter.write_str(op.name()),
            Prim::Values => formatter.write_str("values"),
            Prim::Taken => formatter.write_str("taken"),
            Prim::Host { index, .. } => write!(formatter, "host{index}"),
            Prim::Slot(op, slot) => {
                let name = match op {
                    SlotOp::Load => "load-slot",
                    SlotOp::LoadChecked => "load-slot-checked",
                    SlotOp::Store => "store-slot",
                    SlotOp::StoreChecked => "store-slot-checked",
                };
                write!(formatter, "{name} {slot}")
            }
        }
    }
}

/// Prints `apply ` before a primitive that takes its last argument as a list.
pub struct Spread(pub bool);

impl fmt::Display for Spread {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0 {
            formatter.write_str("apply ")
        } else {
            Ok(())
        }
    }
}

/// Prints the arguments of an instruction, each after a space.
pub struct Args<'a>(pub &'a [Val]);

impl fmt::Display for Args<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            Ok(())
        } else {
            write!(formatter, " {}", Vals(self.0))
        }
    }
}

/// Formats the program for display by printing the top-level function followed by each nested closure
/// function in hierarchical order.
impl fmt::Display for Program<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut todo = vec![self.root()];
        while let Some(function) = todo.pop() {
            let at = todo.len();
            function.print(formatter, &self.functions, &mut todo)?;
            todo[at..].reverse();
        }
        Ok(())
    }
}

impl<'a, 'gc> Function<'a, 'gc> {
    /// Formats the function as human-readable SSA text and appends references to its nested closure functions
    /// to `nested` for subsequent printing.
    fn print<'p>(&self, formatter: &mut fmt::Formatter<'_>, functions: &'p [Function<'a, 'gc>], nested: &mut std::vec::Vec<&'p Function<'a, 'gc>>) -> fmt::Result {
        match self.id {
            Some(id) => write!(formatter, "function {id}")?,
            None => write!(formatter, "function")?,
        }
        if self.takes_none {
            return writeln!(formatter, " takes no arguments");
        }
        // The later clauses are printed right after the first.
        nested.extend(self.more.iter().map(|&clause| &functions[clause as usize]));
        let required = self.params.len() - self.optional as usize;
        write!(formatter, " ({}", Vals(&self.params[..required]))?;
        for param in &self.params[required..] {
            write!(formatter, " [{param}]")?;
        }
        if let Some(rest) = self.rest {
            write!(formatter, " . {rest}")?;
        }
        writeln!(formatter, ") closure {}:", self.this)?;
        for (block_index, block) in self.blocks.iter().enumerate() {
            if block.params.is_empty() {
                write!(formatter, "b{block_index}:")?;
            } else {
                write!(formatter, "b{block_index}({}):", Vals(&block.params))?;
            }
            match block.guard {
                Some(guard) => writeln!(formatter, " guard {guard}")?,
                None => writeln!(formatter)?,
            }
            for inst in &block.insts {
                match inst {
                    Inst::Const(dst, value) => writeln!(formatter, "  {dst} = {}", Constant(value))?,
                    Inst::Upvalue(dst, index) => writeln!(formatter, "  {dst} = upvalue {index}")?,
                    Inst::Prim { dst, prim, args: operands, spread: applied } => writeln!(formatter, "  {dst} = {}{}{}", Spread(*applied), PrimName(*prim), Args(operands))?,
                    Inst::Call { dst, f: callee, args: operands } => writeln!(formatter, "  {dst} = call {callee}{}", Args(operands))?,
                    Inst::Take { dsts, f: callee, args: operands } => writeln!(formatter, "  {} = take {callee}{}", Vals(dsts), Args(operands))?,
                    Inst::Caught { dst, winders: Some(winders) } => writeln!(formatter, "  {dst} = caught {winders}")?,
                    Inst::Caught { dst, winders: None } => writeln!(formatter, "  {dst} = caught")?,
                    Inst::Pin { dst, src } => writeln!(formatter, "  {dst} = pin {src}")?,
                    Inst::Item { dst, vector, index } => writeln!(formatter, "  {dst} = item {vector} {index}")?,
                    Inst::ConstI64(dst, n) => writeln!(formatter, "  {dst}:i64 = {n}")?,
                    Inst::ConstF64(dst, f) => writeln!(formatter, "  {dst}:f64 = {f}")?,
                    Inst::UnboxI64 { dst, src } => writeln!(formatter, "  {dst}:i64 = unbox.i64 {src}")?,
                    Inst::BoxI64 { dst, src } => writeln!(formatter, "  {dst} = box.i64 {src}")?,
                    Inst::UnboxF64 { dst, src } => writeln!(formatter, "  {dst}:f64 = unbox.f64 {src}")?,
                    Inst::BoxF64 { dst, src } => writeln!(formatter, "  {dst} = box.f64 {src}")?,
                    Inst::BoxBool { dst, src } => writeln!(formatter, "  {dst} = box.bool {src}")?,
                    Inst::Unboxed { dst, op, args } => writeln!(formatter, "  {dst} = {}{}", op.name(), Args(args))?,
                    Inst::TestFlonum { dst, src } => writeln!(formatter, "  {dst}:bool = test.f64 {src}")?,
                    Inst::Store { operands: [home, value] } => writeln!(formatter, "  store {home} {value}")?,
                    Inst::Closures { dsts, codes } => {
                        write!(formatter, "  {} = closures", Vals(dsts))?;
                        for code in codes {
                            let function = &functions[code.function as usize];
                            write!(formatter, " [{}", function.id.unwrap_or(0))?;
                            for captured in &code.captures {
                                match captured {
                                    Captured::Val(value) => write!(formatter, " {value}")?,
                                    Captured::Upvalue(upvalue) => write!(formatter, " upvalue {upvalue}")?,
                                }
                            }
                            write!(formatter, "]")?;
                            nested.push(function);
                        }
                        writeln!(formatter)?;
                    }
                }
            }
            match &block.end {
                End::Jump(to, operands) => writeln!(formatter, "  jump {to}({})", Vals(operands))?,
                End::Branch { test, then, other } => writeln!(formatter, "  branch {test} {then} {other}")?,
                End::Switch { index, keys: on, targets, default } => {
                    write!(formatter, "  switch {index}")?;
                    if let Keys::Table { .. } = on {
                        write!(formatter, " table")?;
                    }
                    match on {
                        Keys::From(0) => {}
                        Keys::From(low) => write!(formatter, " from {low}")?,
                        Keys::Of { keys, equal } | Keys::Table { keys, equal } => {
                            let compared = if *equal {
                                "equal"
                            } else {
                                "eqv"
                            };
                            write!(formatter, " {compared}")?;
                            for key in keys {
                                write!(formatter, " {}", Constant(key))?;
                            }
                            write!(formatter, " to")?;
                        }
                    }
                    for target in targets {
                        write!(formatter, " {target}")?;
                    }
                    writeln!(formatter, " else {default}")?
                }
                End::Return(value) => writeln!(formatter, "  return {value}")?,
                End::ReturnAll(value) => writeln!(formatter, "  return-all {value}")?,
                End::ReturnValues { args: operands, spread: applied } => writeln!(formatter, "  {}return-values{}", Spread(*applied), Args(operands))?,
                End::TailCall { f: callee, args: operands } => writeln!(formatter, "  tail-call {callee}{}", Args(operands))?,
                End::TailPrim { prim, args: operands, spread: applied } => writeln!(formatter, "  tail {}{}{}", Spread(*applied), PrimName(*prim), Args(operands))?,
                End::Guard { body, handler } => {
                    let traced = self.guards.iter().find(|guard| guard.handler == *handler).is_some_and(|guard| guard.traced);
                    let untraced = if traced {
                        ""
                    } else {
                        " no-traceback"
                    };
                    writeln!(formatter, "  guard {body} catch {handler}{untraced}")?;
                }
            }
        }
        Ok(())
    }
}
