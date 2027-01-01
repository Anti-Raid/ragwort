//! Programs without types, as [`super::same_program`] compares them.
//!
//! The program in the source and the one that the kernel accepted are both written in this form. Each rule here that rewrites a node is right for every program, so
//! it does not matter which of the two it is used on.

use super::clauses::Shape;
use super::values::Taken;
use std::collections::{HashMap, HashSet};

use ragwort_typekernel::{Lit, Refusal, TermId};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct NodeId(u32);

/// A variable. Each place that makes one has its own number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct Binder(u32);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Node {
    Literal(Lit),
    Local(Binder),
    Global(u32),
    /// A library procedure by its name, as the source has it.
    Library(String),
    /// The definition with this level, or a constant of the kernel, as an accepted program has it. It stands for a library procedure.
    Defined(u32),
    Constant(TermId),
    Maker(u32),
    IsStruct(u32),
    If(NodeId, NodeId, NodeId),
    /// The value of the test of an `If`, as one of its branches: `(and a b)` is `(if a b <kept>)`, and `(or a b)` is `(if a <kept> b)`.
    Kept,
    /// What a well-typed program never reaches.
    Unreachable,
    /// What an accepted program does for each variant, by its position, if the variable has a value of the enum with this number.
    Cases(Binder, u32, Vec<(u32, NodeId)>),
    Let { var: Binder, assigned: bool, value: NodeId, body: NodeId },
    /// A variable that gets its value later.
    Declare(Binder, NodeId),
    Assign(NodeId, NodeId),
    /// A procedure that can call itself, and what uses it.
    Rec(Binder, NodeId, NodeId),
    /// `Guard(error, handler, body)`: the handler runs if the body raises a value, which is then in the variable.
    Guard(Binder, NodeId, NodeId),
    /// The body, and the arms in order.
    Handle(NodeId, Vec<HandledArm>),
    Lambda(Vec<Binder>, NodeId),
    Call(NodeId, Vec<NodeId>),
    /// A procedure with a part for each of these numbers of arguments. The last part can get the rest arguments as a list.
    Clauses(Shape, Vec<NodeId>),
    Pair(NodeId, NodeId),
    /// `(values a b)`, never with one.
    Values(Vec<NodeId>),
    /// `(let-values (((a b) value)) body)`, never with one variable. An accepted program says here what it takes from untyped code.
    Receive(Vec<Binder>, Option<Taken>, NodeId, NodeId),
    /// The list in a variable as the rest arguments of a call.
    Spread(NodeId),
    /// `(consumer a b)` with the values of a term, whose number the source does not say.
    Pass(NodeId, NodeId),
    Field(NodeId, String),
    SetField(NodeId, String, NodeId),
}

/// An arm of a `handle`. The body sees the request and the continuation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct HandledArm {
    pub effect: NodeId,
    pub request: Binder,
    pub resume: Binder,
    pub body: NodeId,
}

pub(super) type Made<T> = Result<T, Refusal>;

/// The nodes of both programs. Equal nodes have equal numbers.
#[derive(Debug)]
pub(super) struct Plain {
    nodes: Vec<Node>,
    ids: HashMap<Node, NodeId>,
    branches: HashMap<(NodeId, NodeId, NodeId), NodeId>,
    binders: u32,
    /// The variables that always have a value and never get another one.
    fixed: HashSet<Binder>,
    /// The variables that are only another name for one of `fixed`.
    aliases: HashMap<Binder, Binder>,
    /// What a procedure such as `not` gives for a true and a false argument.
    answers: HashMap<NodeId, (bool, bool)>,
    /// The procedures that join two lists.
    joins: HashSet<NodeId>,
    null: NodeId,
    steps: u32,
}

impl Plain {
    const MAX_STEPS: u32 = 20_000_000;

    pub fn new(null: Lit) -> Self {
        Self {
            nodes: vec![Node::Literal(null)],
            ids: HashMap::from([(Node::Literal(null), NodeId(0))]),
            branches: HashMap::new(),
            binders: 0,
            fixed: HashSet::new(),
            aliases: HashMap::new(),
            answers: HashMap::new(),
            joins: HashSet::new(),
            null: NodeId(0),
            steps: Self::MAX_STEPS,
        }
    }

    pub fn step(&mut self) -> Made<()> {
        self.steps = self.steps.checked_sub(1).ok_or(Refusal::Limit)?;
        Ok(())
    }

    pub fn get(&self, id: NodeId) -> &Node {
        &self.nodes[id.0 as usize]
    }

    pub fn add(&mut self, node: Node) -> Made<NodeId> {
        self.step()?;
        if let Some(id) = self.ids.get(&node) {
            return Ok(*id);
        }
        let id = NodeId(u32::try_from(self.nodes.len()).map_err(|_| Refusal::Limit)?);
        self.nodes.push(node.clone());
        self.ids.insert(node, id);
        Ok(id)
    }

    pub fn null(&self) -> NodeId {
        self.null
    }

    pub fn bool(&mut self, value: bool) -> Made<NodeId> {
        self.add(Node::Literal(Lit::Bool(value)))
    }

    pub fn binder(&mut self) -> Binder {
        self.binders += 1;
        Binder(self.binders)
    }

    /// Returns a variable that has its value from the start. `assigned` says whether it can get another one.
    pub fn bound(&mut self, assigned: bool) -> Binder {
        let binder = self.binder();
        if !assigned {
            self.fixed.insert(binder);
        }
        binder
    }

    pub fn is_fixed(&self, var: Binder) -> bool {
        self.fixed.contains(&var)
    }

    /// Returns the variable that a value is, if it never changes.
    pub fn fixed_local(&self, value: NodeId) -> Option<Binder> {
        match self.get(value) {
            Node::Local(var) if self.fixed.contains(var) => Some(self.original(*var)),
            _ => None,
        }
    }

    /// Returns the variable that `var` is another name for, or `var` itself.
    pub fn original(&self, var: Binder) -> Binder {
        let mut var = var;
        // An outer variable gets its value after the inner ones.
        while let Some(known) = self.aliases.get(&var) {
            var = *known;
        }
        var
    }

    pub fn set_answers(&mut self, function: NodeId, answers: (bool, bool)) {
        self.answers.insert(function, answers);
    }

    pub fn set_join(&mut self, function: NodeId) {
        self.joins.insert(function);
    }

    pub fn is_local(&self, id: NodeId, var: Binder) -> bool {
        matches!(self.get(id), Node::Local(found) if self.original(*found) == self.original(var))
    }

    /// Returns whether a branch of an `If` is the value of its test, also if it reads the same variable again.
    pub fn is_value_of(&self, branch: NodeId, test: NodeId) -> bool {
        *self.get(branch) == Node::Kept || self.fixed_local(test).is_some_and(|var| self.is_local(branch, var))
    }

    /// Returns whether a literal is true as a test.
    fn constant(&self, id: NodeId) -> Option<bool> {
        match self.get(id) {
            Node::Literal(literal) => Some(!matches!(literal, Lit::Bool(false) | Lit::Nil | Lit::None)),
            _ => None,
        }
    }

    /// Returns where a test goes that has the value `value`, which is the one to keep.
    fn leaf(&self, next: NodeId, value: NodeId) -> NodeId {
        if *self.get(next) == Node::Kept {
            value
        } else {
            next
        }
    }

    /// Returns `(if test then other)` with only simple tests: a test made of `if`, `and`, `or` and `not` becomes an `if` for each part. The branches are the same
    /// nodes in each place, so they take no more space.
    pub fn branch(&mut self, test: NodeId, then: NodeId, other: NodeId) -> Made<NodeId> {
        if let Some(id) = self.branches.get(&(test, then, other)) {
            return Ok(*id);
        }
        let made = match self.get(test).clone() {
            Node::Literal(_) if self.constant(test) == Some(true) => self.leaf(then, test),
            Node::Literal(_) => self.leaf(other, test),
            Node::If(first, second, third) => {
                // The value of `first` is then the value of the whole test.
                let yes = if *self.get(second) == Node::Kept {
                    then
                } else {
                    self.branch(second, then, other)?
                };
                let no = if *self.get(third) == Node::Kept {
                    other
                } else {
                    self.branch(third, then, other)?
                };
                self.branch(first, yes, no)?
            }
            Node::Call(function, arguments) if arguments.len() == 1 && self.answers.contains_key(&function) => {
                let (yes, no) = self.answers.get(&function).copied().unwrap_or((true, false));
                // The procedure gives `#t` or `#f`, whatever its argument was.
                let (on_true, on_false) = (self.bool(true)?, self.bool(false)?);
                let (on_true, on_false) = (self.leaf(then, on_true), self.leaf(other, on_false));
                let [yes, no] = [yes, no].map(|answer| {
                    if answer {
                        on_true
                    } else {
                        on_false
                    }
                });
                self.branch(arguments[0], yes, no)?
            }
            _ => self.add(Node::If(test, then, other))?,
        };
        self.branches.insert((test, then, other), made);
        Ok(made)
    }

    pub fn bind(&mut self, var: Binder, assigned: bool, value: NodeId, body: NodeId) -> Made<NodeId> {
        if !assigned {
            if self.is_local(body, var) {
                return Ok(value);
            }
            // A branch that several places could reach, if constants leave only one of them.
            if let (Node::Lambda(params, branch), Node::Call(function, arguments)) = (self.get(value), self.get(body))
                && params.is_empty()
                && arguments.is_empty()
                && self.is_local(*function, var)
            {
                return Ok(*branch);
            }
            if let Some(made) = self.kept(var, value, body)? {
                return Ok(made);
            }
            if let Some(known) = self.fixed_local(value) {
                self.aliases.insert(var, known);
                return Ok(body);
            }
        }
        self.add(Node::Let { var, assigned, value, body })
    }

    /// Returns `(let ((x value)) (if x then x))` and `(let ((x value)) (if x x other))` as an `if` that keeps the value of its test.
    fn kept(&mut self, var: Binder, value: NodeId, body: NodeId) -> Made<Option<NodeId>> {
        let Node::If(test, then, other) = *self.get(body) else { return Ok(None) };
        if !self.is_local(test, var) || !(self.is_local(then, var) || self.is_local(other, var)) {
            return Ok(None);
        }
        let known = self.fixed_local(value);
        let mut parts = [then, other];
        for part in &mut parts {
            if self.is_local(*part, var) {
                *part = self.add(Node::Kept)?;
            } else if known.is_none() && self.mentions(*part, var)? {
                return Ok(None);
            }
        }
        // Another name for a variable can stay in the branches.
        if let Some(known) = known {
            self.aliases.insert(var, known);
        }
        Ok(Some(self.branch(value, parts[0], parts[1])?))
    }

    /// Returns the procedure that `found` calls with its own parameters in the same order, if reading that procedure does nothing else.
    pub fn passes_to(&self, found: NodeId) -> Option<NodeId> {
        let Node::Lambda(params, body) = self.get(found) else { return None };
        let Node::Call(function, arguments) = self.get(*body) else { return None };
        let is_read = matches!(self.get(*function), Node::Local(_) | Node::Global(_) | Node::Library(_) | Node::Defined(_) | Node::Constant(_) | Node::Maker(_) | Node::IsStruct(_));
        let passes = params.len() == arguments.len() && params.iter().zip(arguments).all(|(param, argument)| self.is_local(*argument, *param) && !self.is_local(*function, *param));
        if is_read && passes {
            Some(*function)
        } else {
            None
        }
    }

    /// The same for a procedure whose last parameter is the list of its rest arguments.
    pub fn passes_rest_to(&self, found: NodeId) -> Option<NodeId> {
        let Node::Lambda(params, body) = self.get(found) else { return None };
        let Node::Call(function, arguments) = self.get(*body) else { return None };
        let (last, before) = arguments.split_last()?;
        let (list, others) = params.split_last()?;
        let Node::Spread(spread) = self.get(*last) else { return None };
        let is_read = matches!(self.get(*function), Node::Local(_) | Node::Defined(_)) && !params.iter().any(|param| self.is_local(*function, *param));
        if is_read && self.is_local(*spread, *list) && self.are_locals(before, others) {
            Some(*function)
        } else {
            None
        }
    }

    pub fn call(&mut self, function: NodeId, arguments: Vec<NodeId>) -> Made<NodeId> {
        // Calling a procedure without parameters is its body.
        if let (Node::Lambda(params, body), []) = (self.get(function), arguments.as_slice())
            && params.is_empty()
        {
            return Ok(*body);
        }
        // Calling a procedure that only passes its arguments on is calling the other one.
        if let Some(other) = self.passes_to(function) {
            return self.call(other, arguments);
        }
        if let [first, second] = *arguments.as_slice()
            && self.joins.contains(&function)
            && let Some(items) = self.items(first)?
        {
            let mut list = second;
            for item in items.into_iter().rev() {
                list = self.add(Node::Pair(item, list))?;
            }
            return Ok(list);
        }
        self.add(Node::Call(function, arguments))
    }

    /// Returns whether the nodes are these variables in the same order.
    pub fn are_locals(&self, nodes: &[NodeId], vars: &[Binder]) -> bool {
        nodes.len() == vars.len() && nodes.iter().zip(vars).all(|(node, var)| self.is_local(*node, *var))
    }

    /// Returns the items of a quoted list.
    pub fn items(&mut self, list: NodeId) -> Made<Option<Vec<NodeId>>> {
        let mut items = Vec::new();
        let mut rest = list;
        while let Node::Pair(first, next) = *self.get(rest) {
            self.step()?;
            items.push(first);
            rest = next;
        }
        if rest == self.null {
            Ok(Some(items))
        } else {
            Ok(None)
        }
    }

    /// Returns whether a node reads or assigns the variable, also by another name.
    pub fn mentions(&mut self, node: NodeId, var: Binder) -> Made<bool> {
        let mut seen = HashSet::new();
        let mut todo = vec![node];
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            self.step()?;
            match self.get(id) {
                Node::Local(found) if self.original(*found) == self.original(var) => return Ok(true),
                Node::Literal(_)
                | Node::Local(_)
                | Node::Global(_)
                | Node::Library(_)
                | Node::Defined(_)
                | Node::Constant(_)
                | Node::Maker(_)
                | Node::IsStruct(_)
                | Node::Kept
                | Node::Unreachable => {}
                Node::If(first, second, third) => todo.extend([*first, *second, *third]),
                Node::SetField(first, _, second) | Node::Assign(first, second) | Node::Pair(first, second) | Node::Pass(first, second) => todo.extend([*first, *second]),
                Node::Let { value, body, .. } | Node::Rec(_, value, body) | Node::Guard(_, value, body) | Node::Receive(_, _, value, body) => todo.extend([*value, *body]),
                Node::Declare(_, body) | Node::Lambda(_, body) | Node::Field(body, _) | Node::Spread(body) => todo.push(*body),
                Node::Clauses(_, parts) | Node::Values(parts) => todo.extend(parts),
                Node::Handle(body, arms) => {
                    todo.push(*body);
                    todo.extend(arms.iter().flat_map(|arm| [arm.effect, arm.body]));
                }
                Node::Call(function, arguments) => {
                    todo.push(*function);
                    todo.extend(arguments);
                }
                Node::Cases(whole, _, arms) => {
                    if self.original(*whole) == self.original(var) {
                        return Ok(true);
                    }
                    todo.extend(arms.iter().map(|(_, arm)| *arm));
                }
            }
        }
        Ok(false)
    }
}
