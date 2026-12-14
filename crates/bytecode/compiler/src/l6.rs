//! L6: the control-flow graph of one function, with a VM instruction chosen for every operation.
//!
//! [`select`](crate::select) builds an L6 function from an [`L5`](crate::l5) function. L6 keeps the
//! blocks and the SSA values of L5. It differs in three ways:
//!
//! - Each instruction names the form the VM runs it in. `(+ x 1)` is an [`Single::AddImm`], a table
//!   access with a constant key is a [`Single::TableRef`] with its hint, and so on.
//! - An instruction is fused into the end of its block where the VM has an instruction for the pair:
//!   a test into the branch on its result ([`End::BranchPrim`]), and an intrinsic into the return of
//!   its result ([`End::ReturnPrim`]).
//! - The function records the order its blocks are emitted in.
//!
//! An instruction lists exactly the values it reads. A constant that became an immediate operand is
//! not among them, so the passes after `select` need no knowledge of immediates.
//!
//! [`allocate`](crate::allocate) then gives every value a register or a spill slot, and
//! [`emit`](crate::emit) writes the bytecode.

use std::slice;

use ragwort_common_alloc::Vec as AVec;
use ragwort_common_types::gc::Value;
use ragwort_bytecode_core::Compare;
use ragwort_bytecode_intrinsics::Intrinsic;

use crate::l5::{self, Block, Captured, Code, Val};
use crate::{Prim, SlotOp};

pub(crate) struct Function<'t, 'gc> {
    /// The L5 function that this function was selected from. It gives the parameters, the number of values and the parameters of each block.
    pub(crate) source: &'t l5::Function<'t, 'gc>,
    /// One block for each block of `source`, at the same index.
    pub(crate) blocks: AVec<'t, BlockData<'t, 'gc>>,
    /// The parameters that have no argument register, in order. The caller passes them in a list, and the function unpacks them on entry.
    pub(crate) unpacked: &'t [Val],
    /// The number of reads of each value by the instructions and block ends of the function. A value that nothing reads gets no register.
    pub(crate) uses: AVec<'t, u32>,
    /// The block that a jump to each block arrives at. It differs from the block itself for an empty block that only jumps on.
    pub(crate) to: AVec<'t, usize>,
    /// The blocks to emit, in the order they are emitted.
    pub(crate) order: AVec<'t, usize>,
    /// For a block that ends with a fused test at the start of a loop, the target that goes on with the loop. A jump back to such a
    /// block can be replaced by a copy of its test that jumps to this target.
    pub(crate) bodies: AVec<'t, Option<Block>>,
    /// The key of each table hint that the instructions of the function use, indexed by hint number. The keys are constants.
    pub(crate) hints: AVec<'t, Value<'gc>>,
    /// The owner token of each dot instruction, indexed by its owner number. See [`Single::DotRef`].
    pub(crate) owners: AVec<'t, Value<'gc>>,
}

pub(crate) struct BlockData<'t, 'gc> {
    pub(crate) insts: AVec<'t, Inst<'t, 'gc>>,
    pub(crate) end: End<'t, 'gc>,
    /// The source site of `end`. For a fused end, this is the site of the instruction that was fused into it.
    pub(crate) end_site: u32,
}

pub(crate) struct Inst<'t, 'gc> {
    pub(crate) kind: Kind<'t, 'gc>,
    /// The values the instruction defines. Only [`Kind::Closures`] defines more than one.
    pub(crate) defs: &'t [Val],
    /// The procedure that a [`Single::Call`] calls, or the table of a [`Single::TableRef`] or [`Single::TableSet`]. It is read before `args`.
    pub(crate) head: Option<Val>,
    /// The values the instruction reads, in operand order. A [`Kind::Closures`] reads its captures instead: see [`Inst::reads`].
    pub(crate) args: &'t [Val],
    /// The source site of the instruction: a site number of the compilation's `Sites`, or 0.
    pub(crate) site: u32,
}

#[derive(Clone, Copy)]
pub(crate) enum Kind<'t, 'gc> {
    /// An instruction that defines one value.
    Single(Single<'gc>),
    /// A call of `head` with `args` that takes as many values as `defs` has, emitted as `Op::Call` and `Op::TakeValues`. See
    /// [`l5::Inst::Take`].
    Take,
    /// Makes one closure for each entry, and defines the values in `defs` in the same order.
    Closures(&'t [Code<'t>]),
    /// Writes `args[1]` to the place of the home `args[0]`. It defines no value.
    Store,
}

/// The form of an instruction that defines one value.
#[derive(Clone, Copy)]
pub(crate) enum Single<'gc> {
    Const(Value<'gc>),
    Upvalue(u32),
    /// `(+ a imm)`, emitted as `Op::AddImm`.
    AddImm(i16),
    /// `(struct-field s k)` or `(struct-fixed-field s k)` with a constant field index, emitted as `Op::StructField`.
    Field(u16),
    /// `(struct-ref s type k)` with a constant struct type and field index, emitted as `Op::StructRef`.
    FieldOf(Value<'gc>, u8),
    /// `(table-ref table key default)` with a constant key, with this hint number. The table is `head`, and the hint holds the key.
    ///
    /// `args` is empty if the default is the constant `#f`, and the instruction is emitted as `Op::TableRefHinted`. Otherwise `args` holds the default, and the instruction is emitted as `Op::TableRefOrHinted`.
    TableRef(u16),
    /// `(table-set! table key value)` with a constant key, emitted as `Op::TableSetHinted` with this hint number. The table is `head`, the hint holds the key, and `args` holds the value.
    TableSet(u16),
    /// `(table-has? table key)` with a constant key, emitted as `Op::TableHasHinted` with this hint number. The table is `head`, the hint holds the key, and `args` is empty.
    TableHas(u16),
    /// `(struct-meta-ref object key)` with a constant key, emitted as `Op::StructMetaRefHinted` with this hint number. The object is
    /// `head`, the hint holds the key, and `args` is empty.
    MetaRef(u16),
    /// `(dot-ref object name owner)` with a constant name and owner, emitted as `Op::DotRefHinted` with this hint number and owner number.
    /// The object is `head`, the hint holds the name, and `args` is empty. The owner is entry number `owner` of [`Function::owners`].
    DotRef(u16, u16),
    /// `(dot-set! object name owner value)`, emitted as `Op::DotSetHinted`, as [`Single::DotRef`] is. `args` holds the value.
    DotSet(u16, u16),
    /// A read or write of a module variable.
    Slot(SlotOp, u32),
    /// An intrinsic, request or machine operation call in its general form. If `spread` is true, the last argument is a list whose elements are passed as arguments.
    Prim { prim: Prim, spread: bool },
    /// A call of `head` with `args`.
    Call,
    /// Receives the value that a guard caught, emitted as `Op::LoadAcc`. `args` holds the value of the guard's `dynamic-wind` state,
    /// if it has one. The VM reads that value from its place, so the instruction only keeps it alive.
    Caught,
    /// Copies its argument to the value it defines, the home of a variable in a guard's body. See [`l5::Inst::Pin`].
    Pin,
}

#[derive(Clone, Copy)]
pub(crate) enum End<'t, 'gc> {
    Jump(Block, &'t [Val]),
    /// Jumps to `other` if `test` is a false value, and to `then` otherwise.
    Branch { test: Val, then: Block, other: Block },
    /// Jumps by a table, as [`l5::End::Switch`] does. `on` says how the index picks a target.
    Switch { index: Val, on: On<'t, 'gc>, targets: &'t [Block], default: Block },
    /// A test of one or two arguments fused with the branch on its result. The VM instruction jumps when the result is true if `branch_if` is set, and when it is false otherwise. The other target is fallen through to.
    /// A comparison with a small integer constant has `imm`: the comparison and the constant. Its `args` then hold only the other operand.
    BranchPrim { intrinsic: Intrinsic, args: &'t [Val], imm: Option<(Compare, i16)>, then: Block, other: Block, branch_if: bool },
    /// The jump back to the loop header `to`, fused with the header's test. The header's parameter `at` is a counter, and the jump
    /// passes it plus `step`. The header compares the counter with `limit`, and does nothing else. So the VM instruction adds to the
    /// counter in place, compares, and goes to `body` if the comparison is `branch_if`, and to `exit` otherwise. `args` pass the
    /// header's parameters. The one at `at` is the sum, which no instruction defines: the end computes it from `counter`. See
    /// `Op::LoopNext`.
    LoopNext { to: Block, args: &'t [Val], at: usize, counter: Val, step: i8, compare: Compare, limit: Limit, body: Block, exit: Block, branch_if: bool },
    Return(Val),
    /// Returns every value of the call that produced the value. See `l5::End::ReturnAll`.
    ReturnAll(Val),
    /// An intrinsic fused with the return of its result.
    ReturnPrim { prim: Prim, args: &'t [Val], spread: bool },
    TailCall { f: Val, args: &'t [Val] },
    /// A request in tail position.
    TailPrim { prim: Prim, args: &'t [Val], spread: bool },
}

/// What the counter of an [`End::LoopNext`] is compared with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Limit {
    /// A value that the loop does not pass.
    Val(Val),
    /// The header's parameter at this position. The jump passes its next value, among its arguments.
    Param(usize),
    Imm(i8),
}

/// How the index of an [`End::Switch`] picks a target.
#[derive(Clone, Copy)]
pub(crate) enum On<'t, 'gc> {
    /// As [`l5::Keys::From`], emitted as `Op::Switch`.
    From(i16),
    /// As [`l5::Keys::Of`], emitted as `Op::SwitchKeys`.
    Of(&'t [Value<'gc>], bool),
    /// As [`l5::Keys::Table`], emitted as `Op::SwitchTable`.
    Table(&'t [Value<'gc>], bool),
    /// The index is a value, and the position of its variant among the variants of this enum's type picks the target. This is a
    /// `variant-index` fused into the switch on its result, emitted as `Op::SwitchVariant`.
    Variant(Value<'gc>),
    /// The index is a value, and the number of its kind picks the target. This is a `kind-index` fused into the switch on
    /// its result, emitted as `Op::SwitchKind`.
    Kind,
}

impl<'t> Inst<'t, '_> {
    /// Returns the values the instruction reads before it defines its own. A closure group reads the values its closures capture, except the closures of the group itself, which capture each other once they exist.
    pub(crate) fn reads(&self) -> Reads<'t> {
        let codes = match self.kind {
            Kind::Closures(codes) => codes,
            _ => &[],
        };
        Reads { head: self.head, args: self.args.iter(), swap: None, defs: self.defs, codes: codes.iter(), captures: [].iter() }
    }
}

impl<'t> End<'t, '_> {
    /// Returns the values the end of a block reads.
    pub(crate) fn reads(&self) -> Reads<'t> {
        let (head, args) = match *self {
            End::Jump(_, args) | End::BranchPrim { args, .. } | End::ReturnPrim { args, .. } | End::TailPrim { args, .. } => (None, args),
            End::LoopNext { args, at, counter, limit, .. } => {
                let head = match limit {
                    Limit::Val(limit) => Some(limit),
                    Limit::Param(_) | Limit::Imm(_) => None,
                };
                // The end reads the counter, not the sum that it passes.
                return Reads { head, args: args.iter(), swap: Some((args[at], counter)), defs: &[], codes: [].iter(), captures: [].iter() };
            }
            End::Branch { test: value, .. } | End::Switch { index: value, .. } | End::Return(value) | End::ReturnAll(value) => (Some(value), &[][..]),
            End::TailCall { f: callee, args } => (Some(callee), args),
        };
        Reads { head, args: args.iter(), swap: None, defs: &[], codes: [].iter(), captures: [].iter() }
    }
}

/// Iterator over the values that an instruction or the end of a block reads. See [`Inst::reads`].
pub(crate) struct Reads<'t> {
    head: Option<Val>,
    args: slice::Iter<'t, Val>,
    /// An argument that is read as another value: `(passed, read)`.
    swap: Option<(Val, Val)>,
    /// The values a closure group defines. They are skipped among its captures.
    defs: &'t [Val],
    codes: slice::Iter<'t, Code<'t>>,
    captures: slice::Iter<'t, Captured>,
}

impl Iterator for Reads<'_> {
    type Item = Val;

    fn next(&mut self) -> Option<Val> {
        if let Some(head) = self.head.take() {
            return Some(head);
        }
        if let Some(&value) = self.args.next() {
            return match self.swap {
                Some((passed, read)) if passed == value => Some(read),
                _ => Some(value),
            };
        }
        loop {
            for captured in self.captures.by_ref() {
                if let Captured::Val(value) = captured
                    && !self.defs.contains(value)
                {
                    return Some(*value);
                }
            }
            self.captures = self.codes.next()?.captures.iter();
        }
    }
}

/// Formats the function as text, one line for each instruction, for tests. A value that nothing reads is marked `unread`.
#[cfg(test)]
impl std::fmt::Display for Function<'_, '_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use crate::l5::{Args, Constant, PrimName, Spread, Vals};
        let source = self.source;
        match source.id {
            Some(id) => write!(formatter, "function {id}")?,
            None => write!(formatter, "function")?,
        }
        write!(formatter, " ({}", Vals(&source.params))?;
        if let Some(rest) = source.rest {
            write!(formatter, " . {rest}")?;
        }
        write!(formatter, ") order")?;
        for &index in self.order.iter() {
            write!(formatter, " b{index}")?;
        }
        if !self.unpacked.is_empty() {
            write!(formatter, ", unpacks {}", Vals(self.unpacked))?;
        }
        if !self.hints.is_empty() {
            write!(formatter, ", {} hints", self.hints.len())?;
        }
        writeln!(formatter, ":")?;
        for (index, block) in self.blocks.iter().enumerate() {
            let params = &source.blocks[index].params;
            write!(formatter, "b{index}")?;
            if !params.is_empty() {
                write!(formatter, "({})", Vals(params))?;
            }
            if self.to[index] != index {
                writeln!(formatter, ": skipped, jumps arrive at b{}", self.to[index])?;
                continue;
            }
            writeln!(formatter, ":")?;
            for inst in &block.insts {
                if inst.defs.is_empty() {
                    write!(formatter, "  ")?;
                } else {
                    write!(formatter, "  {} = ", Vals(inst.defs))?;
                }
                match inst.kind {
                    Kind::Single(Single::Const(value)) => write!(formatter, "{}", Constant(&value))?,
                    Kind::Single(Single::Upvalue(upvalue)) => write!(formatter, "upvalue {upvalue}")?,
                    Kind::Single(Single::AddImm(addend)) => write!(formatter, "add-imm{} {addend}", Args(inst.args))?,
                    Kind::Single(Single::Field(field)) => write!(formatter, "field-imm{} {field}", Args(inst.args))?,
                    Kind::Single(Single::FieldOf(kind, field)) => write!(formatter, "field-of-imm{} {} {field}", Args(inst.args), Constant(&kind))?,
                    Kind::Single(Single::TableRef(hint)) => write!(formatter, "table-ref-hinted {}{} key {} hint {hint}", inst.head.expect("a table instruction has a table"), Args(inst.args), Constant(&self.hints[usize::from(hint)]))?,
                    Kind::Single(Single::TableSet(hint)) => write!(formatter, "table-set-hinted {}{} key {} hint {hint}", inst.head.expect("a table instruction has a table"), Args(inst.args), Constant(&self.hints[usize::from(hint)]))?,
                    Kind::Single(Single::MetaRef(hint)) => write!(formatter, "struct-meta-ref-hinted {} key {} hint {hint}", inst.head.expect("a meta instruction has an object"), Constant(&self.hints[usize::from(hint)]))?,
                    Kind::Single(Single::TableHas(hint)) => write!(formatter, "table-has-hinted {} key {} hint {hint}", inst.head.expect("a table instruction has a table"), Constant(&self.hints[usize::from(hint)]))?,
                    Kind::Single(Single::DotRef(hint, owner)) => write!(formatter, "dot-ref-hinted {} key {} hint {hint} owner {owner}", inst.head.expect("a dot instruction has an object"), Constant(&self.hints[usize::from(hint)]))?,
                    Kind::Single(Single::DotSet(hint, owner)) => write!(formatter, "dot-set-hinted {}{} key {} hint {hint} owner {owner}", inst.head.expect("a dot instruction has an object"), Args(inst.args), Constant(&self.hints[usize::from(hint)]))?,
                    Kind::Single(Single::Slot(op, slot)) => write!(formatter, "{}{}", PrimName(Prim::Slot(op, slot)), Args(inst.args))?,
                    Kind::Single(Single::Prim { prim, spread: applied }) => write!(formatter, "{}{}{}", Spread(applied), PrimName(prim), Args(inst.args))?,
                    Kind::Single(Single::Call) => write!(formatter, "call {}{}", inst.head.expect("a call has a procedure"), Args(inst.args))?,
                    Kind::Take => write!(formatter, "take {}{}", inst.head.expect("a call has a procedure"), Args(inst.args))?,
                    Kind::Single(Single::Caught) => write!(formatter, "caught{}", Args(inst.args))?,
                    Kind::Single(Single::Pin) => write!(formatter, "pin{}", Args(inst.args))?,
                    Kind::Store => write!(formatter, "store{}", Args(inst.args))?,
                    Kind::Closures(codes) => {
                        write!(formatter, "closures")?;
                        for code in codes {
                            write!(formatter, " [fn{}", code.function)?;
                            for captured in &code.captures {
                                match captured {
                                    Captured::Val(value) => write!(formatter, " {value}")?,
                                    Captured::Upvalue(upvalue) => write!(formatter, " upvalue {upvalue}")?,
                                }
                            }
                            write!(formatter, "]")?;
                        }
                    }
                }
                if !inst.defs.is_empty() && inst.defs.iter().all(|def| self.uses[def.0 as usize] == 0) {
                    write!(formatter, " (unread)")?;
                }
                writeln!(formatter)?;
            }
            match block.end {
                End::Jump(to, operands) => writeln!(formatter, "  jump {to}({})", Vals(operands))?,
                End::Branch { test, then, other } => writeln!(formatter, "  branch {test} {then} {other}")?,
                End::Switch { index, on, targets, default } => {
                    write!(formatter, "  switch {index}")?;
                    match on {
                        On::From(0) => {}
                        On::From(low) => write!(formatter, " from {low}")?,
                        On::Of(keys, equal) | On::Table(keys, equal) => {
                            if let On::Table(..) = on {
                                write!(formatter, " table")?;
                            }
                            let compared = if equal {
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
                        On::Variant(kind) => write!(formatter, " variant of {} to", Constant(&kind))?,
                        On::Kind => write!(formatter, " kind to")?,
                    }
                    for target in targets {
                        write!(formatter, " {target}")?;
                    }
                    writeln!(formatter, " else {default}")?
                }
                End::BranchPrim { intrinsic, args: operands, imm, then, other, branch_if } => {
                    let jumps = if branch_if {
                        ", jumps if true"
                    } else {
                        ""
                    };
                    let constant = match imm {
                        Some((_, constant)) => format!(" {constant}"),
                        None => String::new(),
                    };
                    writeln!(formatter, "  branch-on {}{}{constant} {then} {other}{jumps}", intrinsic.name(), Args(operands))?;
                }
                End::LoopNext { to, args: operands, at, counter, step, compare, limit, body, exit, branch_if } => {
                    let limit = match limit {
                        Limit::Val(value) => value.to_string(),
                        Limit::Param(position) => operands[position].to_string(),
                        Limit::Imm(constant) => constant.to_string(),
                    };
                    let sum = operands[at];
                    writeln!(formatter, "  loop-next {to}({}) {sum} = {counter} + {step}, {compare:?} {limit} {body} {exit}, jumps if {branch_if}", Vals(operands))?;
                }
                End::Return(value) => writeln!(formatter, "  return {value}")?,
                End::ReturnAll(value) => writeln!(formatter, "  return-all {value}")?,
                End::ReturnPrim { prim, args: operands, spread: applied } => writeln!(formatter, "  return-of {}{}{}", Spread(applied), PrimName(prim), Args(operands))?,
                End::TailCall { f: callee, args: operands } => writeln!(formatter, "  tail-call {callee}{}", Args(operands))?,
                End::TailPrim { prim, args: operands, spread: applied } => writeln!(formatter, "  tail {}{}{}", Spread(applied), PrimName(prim), Args(operands))?,
            }
        }
        Ok(())
    }
}
