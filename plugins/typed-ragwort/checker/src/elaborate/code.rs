//! The typed program that the elaborator writes. The kernel terms are made from it, and the compiler's code will be too. So the program that the kernel checks is
//! the one that runs.

use ragwort_typekernel::{Base, Lit, NumOp, NumRow, TermId as Type};

use crate::builtins::BuiltinId;
use crate::term::{GlobalId, Span, VarId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeId(u32);

/// A test of a list. Both tell whether it is empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListTest {
    /// `null?`
    Null,
    /// `pair?`
    Pair,
}

/// A step of a program. Each one has a type, see [`Code::ty`]. The parts run in the order in which they are listed.
#[derive(Clone, Debug)]
pub enum Expr {
    Literal(Lit),
    Local(VarId),
    Global(GlobalId),
    /// `proof` is the variable for what the test proves, in both branches. It does not exist at run time.
    If { test: CodeId, proof: Option<VarId>, then: CodeId, other: CodeId },
    /// Runs `first`, drops its value, and gives that of `second`.
    Then { first: CodeId, second: CodeId },
    Let { var: VarId, value: CodeId, body: CodeId },
    /// The values see all the variables, and are made in order.
    Letrec { bindings: Vec<(VarId, CodeId)>, body: CodeId },
    SetLocal(VarId, CodeId),
    SetGlobal(GlobalId, CodeId),
    Lambda { params: Vec<VarId>, body: CodeId },
    Call { callee: CodeId, args: Vec<CodeId> },
    /// A call of a value whose type is `Any`. All arguments are `Any` too.
    CallAny { callee: CodeId, args: Vec<CodeId> },
    /// Arithmetic on two numbers of the same type. A result that is too large for an `Int` is an error in the row `Fixed`.
    Number { op: NumOp, row: NumRow, left: CodeId, right: CodeId },
    /// A library procedure on values of basic types.
    Builtin { id: BuiltinId, args: Vec<CodeId> },
    /// A library procedure that is generic or has lists. `types` is what its type variables stand for.
    Generic { id: BuiltinId, types: Vec<Type>, args: Vec<CodeId> },
    /// A list with these items, followed by those of `tail`.
    Items { items: Vec<CodeId>, tail: Option<CodeId> },
    Pair { first: CodeId, rest: CodeId },
    /// `car`, or `cdr` if `rest` is set, of a pair or a list. An empty list raises an error.
    Half { value: CodeId, rest: bool },
    /// Makes a struct from a value for each field.
    Make { kind: u32, fields: Vec<CodeId> },
    Field { value: CodeId, index: u32 },
    SetField { value: CodeId, index: u32, new: CodeId },
    /// The constructor of a struct as a value.
    Maker(u32),
    /// Tests whether an `Any` is of a struct. `narrow` is the type of that struct.
    IsStruct { kind: u32, value: CodeId, narrow: Type },
    /// Tests with a library procedure whether an `Any` is of the basic type `base`. `narrow` is that type.
    IsBase { id: BuiltinId, base: Base, value: CodeId, narrow: Type },
    /// Tests with a library procedure whether an `Any` is a pair, or a list if `list` is set. `narrow` is that type.
    IsPair { id: BuiltinId, list: bool, value: CodeId, narrow: Type },
    /// Tests a value whose type is a list.
    TestList { value: CodeId, test: ListTest },
    /// Tests whether a value of a type that allows `#nil` is `#nil`.
    IsNil { value: CodeId },
    /// The same value as one of a narrower type. `proof` proves that `value` passed a test for it.
    Narrow { value: CodeId, proof: VarId },
    /// The list `value` as a pair or as `#<null>`. `proof` proves what `test` gave for it.
    NarrowList { value: CodeId, proof: VarId, test: ListTest },
    /// The same value as one of a wider type.
    Widen(CodeId),
    /// The same value as a list, for `#<null>` or a pair. For the kernel this makes a new value, which looks the same at run time.
    Convert(CodeId),
}

#[derive(Clone, Debug)]
struct Node {
    expr: Expr,
    ty: Type,
    span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct Code {
    nodes: Vec<Node>,
    /// The type of each local variable, by its number. The elaborator adds variables of its own.
    vars: Vec<Option<Type>>,
    /// Whether a `set!` names the variable.
    assigned: Vec<bool>,
    /// Whether the variable has one value that is known before anything can read it. A variable of a `letrec` has none at first.
    fixed: Vec<bool>,
}

impl Code {
    pub(super) fn add(&mut self, expr: Expr, ty: Type, span: Span) -> CodeId {
        let id = CodeId(self.nodes.len() as u32);
        self.nodes.push(Node { expr, ty, span });
        id
    }

    /// Returns all steps, also those that no item uses.
    pub fn ids(&self) -> impl Iterator<Item = CodeId> {
        (0..self.nodes.len() as u32).map(CodeId)
    }

    pub fn expr(&self, id: CodeId) -> &Expr {
        &self.nodes[id.0 as usize].expr
    }

    pub fn ty(&self, id: CodeId) -> Type {
        self.nodes[id.0 as usize].ty
    }

    pub fn span(&self, id: CodeId) -> Span {
        self.nodes[id.0 as usize].span
    }

    /// Replaces a step, to see whether the checks notice.
    #[cfg(test)]
    pub(super) fn replace(&mut self, id: CodeId, expr: Expr) -> Expr {
        std::mem::replace(&mut self.nodes[id.0 as usize].expr, expr)
    }

    pub(super) fn new_var(&mut self, ty: Option<Type>, assigned: bool) -> VarId {
        let var = VarId(self.vars.len() as u32);
        self.vars.push(ty);
        self.assigned.push(assigned);
        self.fixed.push(false);
        var
    }

    pub(super) fn set_var_type(&mut self, var: VarId, ty: Type) {
        self.vars[var.0 as usize] = Some(ty);
    }

    /// Returns the type of a variable, once it is known.
    pub fn var_type(&self, var: VarId) -> Option<Type> {
        self.vars[var.0 as usize]
    }

    /// Notes that the variable gets its value where it is bound, by a `let` or a call.
    pub(super) fn bind(&mut self, var: VarId, ty: Type) {
        self.set_var_type(var, ty);
        self.fixed[var.0 as usize] = !self.is_assigned(var);
    }

    pub fn is_fixed(&self, var: VarId) -> bool {
        self.fixed[var.0 as usize]
    }

    pub fn is_assigned(&self, var: VarId) -> bool {
        self.assigned[var.0 as usize]
    }

    pub fn var_count(&self) -> usize {
        self.vars.len()
    }
}
