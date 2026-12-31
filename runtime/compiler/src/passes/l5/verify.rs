//! Checks that an L5 program is well formed, in debug builds and tests: its SSA values, blocks and closure references.

use super::*;

/// The definition site of an SSA value: identifies its basic block, along with an offset (0 for block parameters,
/// or `instruction_index + 1` for instructions).
#[cfg(any(debug_assertions, test))]
#[derive(Clone, Copy)]
struct Def {
    block: usize,
    after: usize,
}

/// A mapping tracking the definition site of every SSA value allocated within a function.
#[cfg(any(debug_assertions, test))]
struct Defs {
    values: u32,
    at: HashMap<Val, Def>,
}

#[cfg(any(debug_assertions, test))]
impl Defs {
    fn define(&mut self, value: Val, def: Def) -> Result<(), String> {
        if value.0 >= self.values {
            return Err(format!("{value} is past the function's values"));
        }
        if self.at.insert(value, def).is_some() {
            return Err(format!("{value} is defined twice"));
        }
        Ok(())
    }

    /// Verifies that value `value` dominates position `at` in block `block`, ensuring it is defined on all paths
    /// reaching this point using the immediate dominator tree `idom`.
    fn check(&self, idom: &[usize], value: Val, block: usize, at: usize) -> Result<(), String> {
        let def = self.at.get(&value).ok_or_else(|| format!("{value}, used in b{block}, isn't defined"))?;
        let ok = if def.block == block {
            def.after < at
        } else {
            Self::dominates(idom, def.block, block)
        };
        if ok {
            Ok(())
        } else {
            Err(format!("{value}, used in b{block}, isn't defined on every way there"))
        }
    }

    fn dominates(idom: &[usize], dominator: usize, mut block: usize) -> bool {
        loop {
            if dominator == block {
                return true;
            }
            if block == 0 {
                return false;
            }
            block = idom[block];
        }
    }
}

impl Program<'_, '_> {
    #[cfg(any(debug_assertions, test))]
    /// Verifies that every function in `program` is well-formed and that at most one closure in a subsequent function
    /// references it. None does if the closure is in code that never runs.
    pub fn verify(&self) -> Result<(), String> {
        let functions = &self.functions;
        if functions.is_empty() {
            return Err("no functions".into());
        }
        let mut made = vec![0usize; functions.len()];
        for (i, function) in functions.iter().enumerate() {
            function.verify(&functions[..i]).map_err(|error| format!("function {i}: {error}"))?;
            // The first clause of a procedure makes the functions of its later clauses part of its code.
            for &clause in &function.more {
                if clause as usize >= i {
                    return Err(format!("function {i} has a later clause {clause} that comes after it"));
                }
                made[clause as usize] += 1;
            }
            for block in &function.blocks {
                for inst in &block.insts {
                    if let Inst::Closures { codes, .. } = inst {
                        codes.iter().for_each(|code| made[code.function as usize] += 1);
                    }
                }
            }
        }
        let last = functions.len() - 1;
        match made.iter().enumerate().find(|&(i, &count)| count > usize::from(i < last)) {
            Some((i, count)) => Err(format!("function {i} is the code of closures {count} functions make")),
            None => Ok(()),
        }
    }
}

impl Function<'_, '_> {
    /// Verifies that function `checked` is well-formed and that any closures it instantiates reference functions
    /// located within the preceding slice `before`.
    #[cfg(any(debug_assertions, test))]
    pub fn verify(&self, before: &[Function<'_, '_>]) -> Result<(), String> {
        let count = self.blocks.len();
        if count == 0 {
            return Err("no blocks".into());
        }
        if !self.blocks[0].params.is_empty() {
            return Err("the entry takes parameters".into());
        }
        let mut defs = Defs { values: self.values, at: HashMap::default() };
        for &value in iter::once(&self.this).chain(&self.params).chain(&self.rest) {
            defs.define(value, Def { block: 0, after: 0 })?;
        }
        for (block_index, block) in self.blocks.iter().enumerate() {
            for &param in &block.params {
                defs.define(param, Def { block: block_index, after: 0 })?;
            }
            for (i, inst) in block.insts.iter().enumerate() {
                for &def in inst.defs() {
                    defs.define(def, Def { block: block_index, after: i + 1 })?;
                }
            }
        }
        let mut preds = vec![std::vec::Vec::new(); count];
        for (block_index, block) in self.blocks.iter().enumerate() {
            for to in block.end.successors() {
                let target = self.blocks.get(to.0 as usize).ok_or_else(|| format!("b{block_index} goes to {to}, which isn't a block"))?;
                if to.0 == 0 {
                    return Err(format!("b{block_index} goes to the entry"));
                }
                preds[to.0 as usize].push(block_index);
                match &block.end {
                    End::Jump(_, args) if args.len() != target.params.len() => {
                        return Err(format!("b{block_index} jumps to {to} with {} values, not {}", args.len(), target.params.len()));
                    }
                    End::Branch { .. } | End::Guard { .. } | End::Switch { .. } if !target.params.is_empty() => return Err(format!("b{block_index} branches to {to}, which takes parameters")),
                    _ => {}
                }
            }
        }
        self.verify_guards(&preds)?;
        let idom = Flow::dominators(&Flow::order(&self.blocks)?, &preds);
        // The register allocator processes blocks in topological/dominator order; every block must appear
        // after its immediate dominator (`idom[b] < b`).
        if let Some(block) = (1..count).find(|&block| idom[block] >= block) {
            return Err(format!("b{block} comes before b{}, which it's only reached through", idom[block]));
        }
        for (block_index, block) in self.blocks.iter().enumerate() {
            for (i, inst) in block.insts.iter().enumerate() {
                // Closures within a mutually recursive group may capture each other's allocated instances.
                let at = if let Inst::Closures { .. } = inst {
                    i + 2
                } else {
                    i + 1
                };
                for value in inst.uses() {
                    defs.check(&idom, value, block_index, at)?;
                }
                match inst {
                    Inst::Upvalue(_, index) if *index >= self.upvalues => return Err(format!("b{block_index} loads upvalue {index} of {}", self.upvalues)),
                    Inst::Closures { dsts, codes } => {
                        if dsts.len() != codes.len() {
                            return Err(format!("b{block_index} makes {} closures into {} values", codes.len(), dsts.len()));
                        }
                        for code in codes {
                            if let Some(&Captured::Upvalue(upvalue)) = code.captures.iter().find(|captured| matches!(captured, Captured::Upvalue(upvalue) if *upvalue >= self.upvalues)) {
                                return Err(format!("b{block_index} captures upvalue {upvalue} of {}", self.upvalues));
                            }
                            let Some(function) = before.get(code.function as usize) else {
                                return Err(format!("a closure in b{block_index} has the code of function {}, which isn't before it", code.function));
                            };
                            if function.upvalues as usize != code.captures.len() {
                                return Err(format!("a closure in b{block_index} captures {} values for {} upvalues", code.captures.len(), function.upvalues));
                            }
                        }
                    }
                    _ => {}
                }
            }
            for value in block.end.uses() {
                defs.check(&idom, value, block_index, block.insts.len() + 1)?;
            }
        }
        self.verify_reps()?;
        Ok(())
    }

    /// Checks that `value` has the representation that `place` needs.
    #[cfg(any(debug_assertions, test))]
    fn expect_rep(&self, value: Val, expected: Rep, place: &str) -> Result<(), String> {
        let actual = self.rep(value);
        if actual != expected {
            return Err(format!("{place}: {value} has rep {actual:?}, expected {expected:?}"));
        }
        Ok(())
    }

    /// Checks representation consistency across instructions, block jumps, and boundaries.
    #[cfg(any(debug_assertions, test))]
    fn verify_reps(&self) -> Result<(), String> {
        if !self.reps.is_empty() && self.reps.len() != self.values as usize {
            return Err(format!("reps length {} doesn't match values {}", self.reps.len(), self.values));
        }
        for &value in iter::once(&self.this).chain(&self.params).chain(&self.rest) {
            self.expect_rep(value, Rep::Tagged, "function entry")?;
        }
        for (block_index, block) in self.blocks.iter().enumerate() {
            for inst in &block.insts {
                match inst {
                    Inst::Const(dst, _) | Inst::Upvalue(dst, _) | Inst::Caught { dst, .. } => self.expect_rep(*dst, Rep::Tagged, "tagged def")?,
                    Inst::ConstI64(dst, _) => self.expect_rep(*dst, Rep::I64, "const.i64")?,
                    Inst::ConstF64(dst, _) => self.expect_rep(*dst, Rep::F64, "const.f64")?,
                    Inst::UnboxI64 { dst, src } => {
                        self.expect_rep(*src, Rep::Tagged, "unbox.i64 src")?;
                        self.expect_rep(*dst, Rep::I64, "unbox.i64 dst")?;
                    }
                    Inst::BoxI64 { dst, src } => {
                        self.expect_rep(*src, Rep::I64, "box.i64 src")?;
                        self.expect_rep(*dst, Rep::Tagged, "box.i64 dst")?;
                    }
                    Inst::UnboxF64 { dst, src } => {
                        self.expect_rep(*src, Rep::Tagged, "unbox.f64 src")?;
                        self.expect_rep(*dst, Rep::F64, "unbox.f64 dst")?;
                    }
                    Inst::BoxF64 { dst, src } => {
                        self.expect_rep(*src, Rep::F64, "box.f64 src")?;
                        self.expect_rep(*dst, Rep::Tagged, "box.f64 dst")?;
                    }
                    Inst::BoxBool { dst, src } => {
                        self.expect_rep(*src, Rep::Bool, "box.bool src")?;
                        self.expect_rep(*dst, Rep::Tagged, "box.bool dst")?;
                    }
                    Inst::Unboxed { dst, op, args } => {
                        if args.len() != op.arity() {
                            return Err(format!("b{block_index}: {} expects {} args, got {}", op.name(), op.arity(), args.len()));
                        }
                        for &arg in args {
                            self.expect_rep(arg, op.arg_rep(), op.name())?;
                        }
                        self.expect_rep(*dst, op.dst_rep(), op.name())?;
                    }
                    Inst::TestFlonum { dst, src } => {
                        self.expect_rep(*src, Rep::Tagged, "test.f64 src")?;
                        self.expect_rep(*dst, Rep::Bool, "test.f64 dst")?;
                    }
                    Inst::Prim { dst, args, .. } => {
                        for &arg in args {
                            self.expect_rep(arg, Rep::Tagged, "prim arg")?;
                        }
                        self.expect_rep(*dst, Rep::Tagged, "prim dst")?;
                    }
                    Inst::Call { dst, f, args } => {
                        self.expect_rep(*f, Rep::Tagged, "call callee")?;
                        for &arg in args {
                            self.expect_rep(arg, Rep::Tagged, "call arg")?;
                        }
                        self.expect_rep(*dst, Rep::Tagged, "call dst")?;
                    }
                    Inst::Take { dsts, f, args } => {
                        self.expect_rep(*f, Rep::Tagged, "take callee")?;
                        for &arg in args {
                            self.expect_rep(arg, Rep::Tagged, "take arg")?;
                        }
                        for &dst in dsts {
                            self.expect_rep(dst, Rep::Tagged, "take dst")?;
                        }
                    }
                    Inst::Closures { dsts, codes } => {
                        for &dst in dsts {
                            self.expect_rep(dst, Rep::Tagged, "closure dst")?;
                        }
                        for code in codes {
                            for cap in &code.captures {
                                if let Captured::Val(v) = cap {
                                    self.expect_rep(*v, Rep::Tagged, "closure capture")?;
                                }
                            }
                        }
                    }
                    Inst::Pin { dst, src } => {
                        self.expect_rep(*src, Rep::Tagged, "pin src")?;
                        self.expect_rep(*dst, Rep::Tagged, "pin dst")?;
                    }
                    Inst::Store { operands: [home, val] } => {
                        self.expect_rep(*home, Rep::Tagged, "store home")?;
                        self.expect_rep(*val, Rep::Tagged, "store val")?;
                    }
                    Inst::Item { dst, vector, .. } => {
                        self.expect_rep(*vector, Rep::Tagged, "item vector")?;
                        self.expect_rep(*dst, Rep::Tagged, "item dst")?;
                    }
                }
            }
            match &block.end {
                End::Jump(to, args) => {
                    let params = &self.blocks[to.0 as usize].params;
                    for (&arg, &param) in args.iter().zip(params.iter()) {
                        let (a, p) = (self.rep(arg), self.rep(param));
                        if a != p {
                            return Err(format!("b{block_index} jumps to {to} passing {arg}:{a:?} for {param}:{p:?}"));
                        }
                    }
                }
                End::Branch { test, .. } => {
                    let r = self.rep(*test);
                    if !matches!(r, Rep::Tagged | Rep::Bool) {
                        return Err(format!("b{block_index} branches on {test}:{r:?}"));
                    }
                }
                End::Switch { index, .. } => self.expect_rep(*index, Rep::Tagged, "switch index")?,
                End::Return(v) | End::ReturnAll(v) => self.expect_rep(*v, Rep::Tagged, "return")?,
                End::ReturnValues { args, .. } => {
                    for &v in args {
                        self.expect_rep(v, Rep::Tagged, "return_values")?;
                    }
                }
                End::TailCall { f, args } => {
                    self.expect_rep(*f, Rep::Tagged, "tail_call f")?;
                    for &v in args {
                        self.expect_rep(v, Rep::Tagged, "tail_call arg")?;
                    }
                }
                End::TailPrim { args, .. } => {
                    for &v in args {
                        self.expect_rep(v, Rep::Tagged, "tail_prim arg")?;
                    }
                }
                End::Guard { .. } => {}
            }
        }
        Ok(())
    }

    /// Checks the guards of `checked`. A guard's handler starts with [`Inst::Caught`], and only the block that starts the guard goes
    /// to it. The body is in the guard, and the handler in the guard around it. `Caught` is nowhere else.
    #[cfg(any(debug_assertions, test))]
    fn verify_guards(&self, preds: &[std::vec::Vec<usize>]) -> Result<(), String> {
        let mut handlers = vec![false; self.blocks.len()];
        for (block_index, block) in self.blocks.iter().enumerate() {
            let End::Guard { body, handler } = block.end else { continue };
            let (body, handler) = (body.0 as usize, handler.0 as usize);
            let Some(guard) = self.blocks[body].guard else {
                return Err(format!("b{block_index} starts a guard at b{body}, which is in none"));
            };
            if self.guards.get(guard as usize).map(|guard| guard.handler.0 as usize) != Some(handler) {
                return Err(format!("b{block_index} starts a guard whose handler isn't b{handler}"));
            }
            if self.blocks[handler].guard != block.guard {
                return Err(format!("the handler b{handler} isn't in the guard of b{block_index}"));
            }
            if preds[handler] != [block_index] {
                return Err(format!("the handler b{handler} is reached from more than b{block_index}"));
            }
            if !matches!(self.blocks[handler].insts.first(), Some(Inst::Caught { .. })) {
                return Err(format!("the handler b{handler} doesn't start with caught"));
            }
            handlers[handler] = true;
        }
        for (block_index, block) in self.blocks.iter().enumerate() {
            let start = usize::from(handlers[block_index]);
            if block.insts.iter().skip(start).any(|inst| matches!(inst, Inst::Caught { .. })) {
                return Err(format!("b{block_index} has caught where no handler starts"));
            }
        }
        Ok(())
    }
}
