//! The expander's representation of syntax: a tree of nodes stored on the host. The storage is
//! charged to the arena's budget. Each node has a scope set and the source span it came from. A [`Stx`] is a
//! node index with pending scope operations. `Tree::view` passes the operations on to the node's children.
//!
//! The collector does not trace the arena values that the nodes hold. So a tree must be used and
//! dropped within the step that created it.

use ragwort_reader_scheme::Build;
use ragwort_common_types::gc::{Mutation, OutOfMemory, ScratchVec, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::symbol::{Keyword, Symbol};
use ragwort_common_types::syntax::{Abbreviation, SyntaxKind, SyntaxSpan};
use ragwort_common_types::vector::Vectors;

use crate::expander::scope::{self, Map, Op, Ops, Scope, Scopes, Seeded, Set};

/// A piece of syntax: the index of a node, and the scope operations pending on the node and its children.
#[derive(Clone, Copy, Debug)]
pub struct Stx {
    node: u32,
    ops: Ops,
}

#[derive(Clone, Copy)]
enum Shape<'gc> {
    Id(Symbol<'gc>),
    Datum(Value<'gc>),
    /// The items are `kids[first..first + len]`. If `dotted`, the last item is the tail of an improper list.
    List { first: u32, len: u32, dotted: bool },
    Vector { first: u32, len: u32 },
}

#[derive(Clone, Copy)]
struct Node<'gc> {
    shape: Shape<'gc>,
    scopes: Set,
    span: SyntaxSpan<'gc>,
}

/// The nodes and scopes that a tree held at one point. See [`Tree::mark`].
#[derive(Clone, Copy)]
pub struct Mark {
    nodes: u32,
    kids: u32,
    pub scopes: scope::Mark,
}

impl Mark {
    /// Returns whether `stx` existed at the mark: its node and its pending operations.
    pub fn keeps(&self, stx: Stx) -> bool {
        stx.node < self.nodes && self.scopes.keeps_ops(stx.ops)
    }
}

/// The shape of a node, with its children as [`Stx`] values. `List` holds the items and the tail of an improper list.
pub enum View<'gc> {
    Id,
    Datum(Value<'gc>),
    List(Vec<Stx>, Option<Stx>),
    Vector(Vec<Stx>),
}

/// The bytes charged for each entry of `Tree::origins` and `Tree::properties`.
const ORIGIN: usize = 16;

pub struct Tree<'a, 'gc> {
    mc: &'a Mutation<'gc>,
    nodes: ScratchVec<'gc, Node<'gc>>,
    kids: ScratchVec<'gc, Stx>,
    pub scopes: Scopes<'gc>,
    /// The symbol that each reader abbreviation stands for, indexed by the abbreviation's number.
    abbreviations: Vec<Symbol<'gc>>,
    /// The binding value of each identifier that came from the expansion of another module, keyed by the identifier's node. See [`Tree::origin`].
    origins: Map<u32, Value<'gc>>,
    /// The list of the properties on each part that has some, keyed by its node. See [`Tree::properties`].
    properties: Map<u32, Stx>,
}

impl<'a, 'gc> Tree<'a, 'gc> {
    pub fn new(mc: &'a Mutation<'gc>, abbreviations: Vec<Symbol<'gc>>, hasher: Seeded) -> Result<Self, OutOfMemory> {
        Ok(Self { mc, nodes: ScratchVec::new(mc), kids: ScratchVec::new(mc), scopes: Scopes::new(mc, hasher)?, abbreviations, origins: Map::with_hasher(hasher), properties: Map::with_hasher(hasher) })
    }

    /// Returns a mark of the nodes and scopes so far.
    pub fn mark(&self) -> Mark {
        Mark { nodes: self.nodes.len() as u32, kids: self.kids.len() as u32, scopes: self.scopes.mark() }
    }

    /// Removes the nodes, sets and operations made since `mark`. Their ids can be given out again. So no [`Stx`] made since the mark may
    /// be used afterwards.
    pub fn roll_back(&mut self, mark: &Mark) {
        // The work is that of the nodes made since the mark. The maps also hold those of every earlier form.
        let before = self.origins.len() + self.properties.len();
        if before > 0 {
            for node in mark.nodes..self.nodes.len() as u32 {
                self.origins.remove(&node);
                self.properties.remove(&node);
            }
        }
        self.scopes.refund((before - self.origins.len() - self.properties.len()) * ORIGIN);
        self.nodes.truncate(mark.nodes as usize);
        self.kids.truncate(mark.kids as usize);
        self.scopes.roll_back(&mark.scopes);
    }

    fn node(&self, stx: Stx) -> Node<'gc> {
        self.nodes[stx.node as usize]
    }

    fn make(&mut self, shape: Shape<'gc>, scopes: Set, span: SyntaxSpan<'gc>) -> Result<Stx, OutOfMemory> {
        let node = u32::try_from(self.nodes.len()).map_err(|_| OutOfMemory)?;
        self.nodes.push(Node { shape, scopes, span })?;
        Ok(Stx { node, ops: Ops::NONE })
    }

    fn parts(&mut self, parts: impl IntoIterator<Item = Stx>) -> Result<(u32, u32), OutOfMemory> {
        let first = self.kids.len();
        for part in parts {
            self.kids.push(part)?;
        }
        let len = self.kids.len() - first;
        Ok((u32::try_from(first).map_err(|_| OutOfMemory)?, len as u32))
    }

    pub fn id(&mut self, symbol: Symbol<'gc>, scopes: Set, span: SyntaxSpan<'gc>) -> Result<Stx, OutOfMemory> {
        self.make(Shape::Id(symbol), scopes, span)
    }

    /// Records `binding` as the origin of the identifier `id`.
    pub fn set_origin(&mut self, id: Stx, binding: Value<'gc>) -> Result<(), OutOfMemory> {
        self.scopes.charge(ORIGIN)?;
        self.origins.insert(id.node, binding);
        Ok(())
    }

    /// Returns the origin of the identifier `id`, if it has one. The origin is the binding value that the identifier's syntax object carried
    /// when a macro of another module introduced it. It says what the identifier refers to in that module.
    pub fn origin(&self, id: Stx) -> Option<Value<'gc>> {
        self.origins.get(&id.node).copied()
    }

    /// Returns the list of the properties that are written on `stx` itself, the newest first, if there are any. Each is `(key)` or `(key datum)`. The scopes of `stx` are also added to the
    /// names in them.
    pub fn properties(&mut self, stx: Stx) -> Result<Option<Stx>, OutOfMemory> {
        let Some(&(mut properties)) = self.properties.get(&stx.node) else { return Ok(None) };
        properties.ops = self.scopes.compose(properties.ops, stx.ops)?;
        Ok(Some(properties))
    }

    /// Returns whether `stx` has properties of its own.
    pub fn has_properties(&self, stx: Stx) -> bool {
        self.properties.contains_key(&stx.node)
    }

    /// Returns `stx` with the list `properties` in place of its properties, or without properties.
    pub fn with_properties(&mut self, stx: Stx, properties: Option<Stx>) -> Result<Stx, OutOfMemory> {
        let (scopes, origin) = (self.scopes_of(stx)?, self.origin(stx));
        let node = self.node(stx);
        // The new node has no pending operations, since the properties have theirs already. So the items get them here.
        let shape = match node.shape {
            Shape::List { first, len, dotted } if stx.ops != Ops::NONE => {
                let items = self.kids_of(stx, first, len)?;
                let (first, len) = self.parts(items)?;
                Shape::List { first, len, dotted }
            }
            Shape::Vector { first, len } if stx.ops != Ops::NONE => {
                let items = self.kids_of(stx, first, len)?;
                let (first, len) = self.parts(items)?;
                Shape::Vector { first, len }
            }
            shape => shape,
        };
        let made = self.make(shape, scopes, node.span)?;
        if let Some(origin) = origin {
            self.set_origin(made, origin)?;
        }
        if let Some(properties) = properties {
            self.scopes.charge(ORIGIN)?;
            self.properties.insert(made.node, properties);
        }
        Ok(made)
    }

    /// Returns `stx` with `property` in front of its properties.
    pub fn with_property(&mut self, stx: Stx, property: Stx) -> Result<Stx, OutOfMemory> {
        let mut properties = vec![property];
        if let Some(others) = self.properties(stx)?
            && let View::List(others, _) = self.view(others)?
        {
            properties.extend(others);
        }
        let properties = self.list(&properties, None, self.span(property))?;
        self.with_properties(stx, Some(properties))
    }

    pub fn datum(&mut self, value: Value<'gc>, span: SyntaxSpan<'gc>) -> Result<Stx, OutOfMemory> {
        self.make(Shape::Datum(value), Set::EMPTY, span)
    }

    pub fn list(&mut self, items: &[Stx], tail: Option<Stx>, span: SyntaxSpan<'gc>) -> Result<Stx, OutOfMemory> {
        let (first, len) = self.parts(items.iter().copied().chain(tail))?;
        self.make(Shape::List { first, len, dotted: tail.is_some() }, Set::EMPTY, span)
    }

    pub fn vector(&mut self, items: &[Stx], span: SyntaxSpan<'gc>) -> Result<Stx, OutOfMemory> {
        let (first, len) = self.parts(items.iter().copied())?;
        self.make(Shape::Vector { first, len }, Set::EMPTY, span)
    }

    pub fn span(&self, stx: Stx) -> SyntaxSpan<'gc> {
        self.node(stx).span
    }

    /// Returns `stx` with the operation `op` on `scope` pending. `Op::Flip` removes `scope` if the syntax has it, and adds it otherwise.
    pub fn with(&mut self, stx: Stx, scope: Scope, op: Op) -> Result<Stx, OutOfMemory> {
        let op = self.scopes.op(scope, op)?;
        Ok(Stx { node: stx.node, ops: self.scopes.compose(stx.ops, op)? })
    }

    /// Returns the scope set of `stx`, with its pending operations applied.
    pub fn scopes_of(&mut self, stx: Stx) -> Result<Set, OutOfMemory> {
        self.scopes.apply(self.node(stx).scopes, stx.ops)
    }

    /// Returns the names of every identifier node, as the bits of their symbols' values.
    pub fn names(&self) -> impl Iterator<Item = u64> + '_ {
        self.nodes.iter().filter_map(|node| match node.shape {
            Shape::Id(symbol) => Some(symbol.value(self.mc).to_bits()),
            _ => None,
        })
    }

    pub fn symbol(&self, stx: Stx) -> Option<Symbol<'gc>> {
        match self.node(stx).shape {
            Shape::Id(symbol) => Some(symbol),
            _ => None,
        }
    }

    /// Returns the keyword if `stx` is a keyword datum, such as `#:name`.
    pub fn keyword(&self, stx: Stx) -> Option<Keyword<'gc>> {
        match self.node(stx).shape {
            Shape::Datum(value) => Keyword::of(value),
            _ => None,
        }
    }

    pub fn view(&mut self, stx: Stx) -> Result<View<'gc>, OutOfMemory> {
        Ok(match self.node(stx).shape {
            Shape::Id(_) => View::Id,
            Shape::Datum(value) => View::Datum(value),
            Shape::List { first, len, dotted } => {
                let mut items = self.kids_of(stx, first, len)?;
                let tail = if dotted {
                    items.pop()
                } else {
                    None
                };
                View::List(items, tail)
            }
            Shape::Vector { first, len } => View::Vector(self.kids_of(stx, first, len)?),
        })
    }

    /// Returns the kind of `stx` if it is a list or vector with items.
    pub fn shape(&self, stx: Stx) -> Option<SyntaxKind> {
        match self.node(stx).shape {
            Shape::List { len: 1.., .. } => Some(SyntaxKind::List),
            Shape::Vector { len: 1.., .. } => Some(SyntaxKind::Vector),
            _ => None,
        }
    }

    /// Returns the first item of `stx` if it is a proper list with at least one item. Only that item gets the pending operations, so this
    /// is cheaper than [`Tree::view`].
    pub fn first(&mut self, stx: Stx) -> Result<Option<Stx>, OutOfMemory> {
        let Shape::List { first, len, dotted: false } = self.node(stx).shape else { return Ok(None) };
        if len == 0 {
            return Ok(None);
        }
        let mut kid = self.kids[first as usize];
        kid.ops = self.scopes.compose(kid.ops, stx.ops)?;
        Ok(Some(kid))
    }

    fn kids_of(&mut self, stx: Stx, first: u32, len: u32) -> Result<Vec<Stx>, OutOfMemory> {
        let range = first as usize..(first + len) as usize;
        let mut kids = self.kids[range].to_vec();
        if stx.ops == Ops::NONE {
            return Ok(kids);
        }
        for kid in &mut kids {
            kid.ops = self.scopes.compose(kid.ops, stx.ops)?;
        }
        Ok(kids)
    }

    /// Returns the datum of `root`, without scopes and spans. The traversal uses an explicit
    /// stack, and builds each list or vector from the data of its items.
    pub fn strip(&mut self, root: Stx) -> Result<Value<'gc>, OutOfMemory> {
        enum Task {
            Visit(Stx),
            /// Builds a list from the last `len` data produced. If the list is dotted, the last datum is its tail.
            List(u32, bool),
            Vector(u32),
        }
        let mc = self.mc;
        let (mut todo, mut done) = (vec![Task::Visit(root)], Vec::new());
        while let Some(task) = todo.pop() {
            let stx = match task {
                Task::Visit(stx) => stx,
                Task::List(len, dotted) => {
                    let mut items = done.split_off(done.len() - len as usize);
                    let tail = if dotted {
                        items.pop().expect("a dotted list has a tail")
                    } else {
                        Value::NULL
                    };
                    done.push(Pairs::new(mc).list_with_tail(items, tail)?);
                    continue;
                }
                Task::Vector(len) => {
                    let items = done.split_off(done.len() - len as usize);
                    done.push(Vectors::new(mc).immutable_from_slice(&items)?.value(mc));
                    continue;
                }
            };
            let (first, len, made) = match self.node(stx).shape {
                Shape::Id(symbol) => {
                    done.push(symbol.value(mc));
                    continue;
                }
                Shape::Datum(value) => {
                    done.push(value);
                    continue;
                }
                Shape::List { first, len, dotted } => (first, len, Task::List(len, dotted)),
                Shape::Vector { first, len } => (first, len, Task::Vector(len)),
            };
            todo.push(made);
            todo.extend((first..first + len).rev().map(|i| Task::Visit(self.kids[i as usize])));
        }
        Ok(done.pop().expect("the root's stripped"))
    }
}

/// The reader builds nodes with empty scope sets straight into the tree. An abbreviation becomes a list of two items: its name and the
/// abbreviated datum.
impl<'gc> Build<'gc> for Tree<'_, 'gc> {
    type Node = Stx;

    fn identifier(&mut self, symbol: Symbol<'gc>, span: SyntaxSpan<'gc>) -> Result<Stx, OutOfMemory> {
        self.id(symbol, Set::EMPTY, span)
    }

    fn literal(&mut self, value: Value<'gc>, span: SyntaxSpan<'gc>) -> Result<Stx, OutOfMemory> {
        self.datum(value, span)
    }

    fn list(&mut self, items: &[Stx], tail: Option<Stx>, span: SyntaxSpan<'gc>) -> Result<Stx, OutOfMemory> {
        Tree::list(self, items, tail, span)
    }

    fn vector(&mut self, items: &[Stx], span: SyntaxSpan<'gc>) -> Result<Stx, OutOfMemory> {
        Tree::vector(self, items, span)
    }

    fn abbreviation(&mut self, abbreviation: Abbreviation, datum: Stx, span: SyntaxSpan<'gc>) -> Result<Stx, OutOfMemory> {
        let name = self.id(self.abbreviations[abbreviation as usize], Set::EMPTY, span)?;
        Tree::list(self, &[name, datum], None, span)
    }

    fn is_property(&self, node: Stx) -> bool {
        let Shape::List { first, len: 1 | 2, dotted: false } = self.node(node).shape else { return false };
        self.symbol(self.kids[first as usize]).is_some()
    }

    fn marked(&mut self, node: Stx, property: Stx) -> Result<Stx, OutOfMemory> {
        self.with_property(node, property)
    }

    fn literal_value(&self, node: Stx) -> Option<Value<'gc>> {
        match self.node(node).shape {
            Shape::Datum(value) => Some(value),
            _ => None,
        }
    }

    fn span(&self, node: Stx) -> SyntaxSpan<'gc> {
        Tree::span(self, node)
    }
}
