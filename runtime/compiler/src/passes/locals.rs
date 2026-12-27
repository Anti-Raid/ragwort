//! Optional pass (`L2 -> L2`, after `cp0`): scalar replacement of local structs, boxes and tables.
//!
//! Runs after cp0 so uses exposed by inlining can qualify. A struct used only through eligible
//! field reads and writes can be replaced by field variables. For example, `(let ((c (cell 0)))
//! (set-cell-v! c 5) (cell-v c))` becomes a local variable initialized to zero, assigned five, then
//! read. A box is a struct with one mutable field: `unbox` reads it and `set-box!` writes it.
//!
//! A table literal with constant keys, `(make-shaped-table shape v ...)`, holds every key of its shape, so it is a struct whose
//! fields are its keys. `table-ref`, `table-has?` and `table-set!` with a constant key, and `table-length`, `table-frozen?` and
//! `table?`, become reads, writes and constants. A key that the shape lacks reads the default, as the table would. `t.x` and
//! `(set! t.x v)` are the same as `table-ref` with the default `#nil` and `table-set!`.
//!
//! One other use, such as the call that cp0 keeps beside a procedure it inlined in case the procedure changes, does not keep the
//! allocation: it moves there, made from the fields as they are then. That is the same object to the program only if the use runs
//! at most once and no field is used after it, so it must not be in a lambda, and no field use may follow it. Any other use that
//! requires the struct itself keeps the allocation: a second such use, or one that breaks those conditions.

use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::table::Shape;
use ragwort_common_core::objects::{StructType, StructTypeFields};
use ragwort_common_intrinsics::Intrinsic;

use crate::passes::hash::{HashMap, HashSet};
use crate::passes::ir::Supply;
use crate::passes::ir::l2::{Bind, Id, L2, Node, Span};
use crate::passes::{Prim, Var};
use ragwort_common_core::structs::Structs;

/// A struct, box or table allocation bound by a `let`, recording its type and binding node.
struct Made<'id, 'gc> {
    kind: Allocation<'gc>,
    binder: Id<'id>,
    /// The arguments of the allocating call. The field values follow the [`Allocation::skipped`] ones.
    args: Span<'id, Id<'id>>,
    /// Field reads and writes. Replacement is allowed only when these account for every use of the
    /// struct variable but one that the allocation can move to.
    uses: Vec<(Id<'id>, Use<'id, 'gc>)>,
}

/// What a [`Made`] allocates.
#[derive(Clone, Copy)]
enum Allocation<'gc> {
    Struct(Gc<'gc, StructType>),
    Box,
    /// A table of `shape`, frozen at once if the flag says so.
    Table(Shape<'gc>, bool),
}

impl Allocation<'_> {
    /// Returns the number of arguments of the allocating call that come before the field values: the struct type or shape.
    fn skipped(self) -> usize {
        match self {
            Allocation::Struct(_) | Allocation::Table(..) => 1,
            Allocation::Box => 0,
        }
    }

    /// Returns the intrinsic that makes the allocation from its arguments.
    fn maker(self) -> Intrinsic {
        match self {
            Allocation::Struct(_) => Intrinsic::MakeStruct,
            Allocation::Box => Intrinsic::MakeBox,
            Allocation::Table(..) => Intrinsic::MakeShapedTable,
        }
    }
}

/// A use of an allocation that can be replaced by a read or write of a local variable, or by a value.
#[derive(Clone, Copy)]
enum Use<'id, 'gc> {
    Read(usize),
    /// Reads a field after evaluating the node: a `table-ref` whose default is evaluated whether or not it is used.
    ReadAfter(usize, Id<'id>),
    Write(usize, Id<'id>),
    /// Becomes the node: the default of a `table-ref` of a key that the shape lacks.
    Node(Id<'id>),
    Constant(Value<'gc>),
}

impl<'id, 'gc> L2<'id, 'gc> {
    /// Replaces eligible structs, boxes and tables reachable from `root` when all uses are field reads or writes, but for at
    /// most one that the allocation moves to.
    pub(crate) fn replace_structs(&mut self, mc: &Mutation<'gc>, root: Id<'id>, supply: &mut Supply) {
        let (mut made, mut refs, mut assigned) = (HashMap::<Var, Made<'id, 'gc>>::default(), HashMap::<Var, Vec<Id<'id>>>::default(), HashSet::default());
        // The structs in the order of their `let`s, so that the replacement does not depend on the hash order.
        let mut order = Vec::new();
        for id in self.deep(root) {
            match self[id] {
                Node::Ref(var) => refs.entry(var).or_default().push(id),
                Node::Set(var, _) => _ = assigned.insert(var),
                Node::Let(binds, _) => {
                    for &bind in &self[binds] {
                        let Bind::Val(var, init) = bind else { continue };
                        let (kind, args) = if let Some((kind, args)) = self.made_struct(mc, init) {
                            (Allocation::Struct(kind), args)
                        } else if let Node::Intrinsic(Prim::Intrinsic(Intrinsic::MakeBox), args) = self[init]
                            && self[args].len() == 1
                        {
                            (Allocation::Box, args)
                        } else if let Some((frozen, args)) = self.made_table(mc, init)
                            && let Some(shape) = self[args].first().and_then(|&shape| self[shape].quoted()).and_then(Shape::of)
                        {
                            (Allocation::Table(shape, frozen), args)
                        } else {
                            continue;
                        };
                        made.insert(var, Made { kind, binder: id, args, uses: Vec::new() });
                        order.push(var);
                    }
                }
                _ => {}
            }
        }
        if made.is_empty() {
            return;
        }
        let found: Vec<(Var, Id<'id>, Use<'id, 'gc>)> = self.deep(root).filter_map(|id| Some((id, self.field_use(mc, &made, id)?))).map(|(id, (var, field))| (var, id, field)).collect();
        for (var, id, field) in found {
            made.get_mut(&var).expect("a struct's variable").uses.push((id, field));
        }
        for var in order {
            let Some(struct_made) = made.remove(&var) else { continue };
            if assigned.contains(&var) {
                continue;
            }
            let all = refs.get(&var).map_or(&[][..], Vec::as_slice);
            let escape = match all.len().checked_sub(struct_made.uses.len()) {
                Some(0) => None,
                Some(1) => match self.escape(&struct_made, all) {
                    Some(escape) => Some(escape),
                    None => continue,
                },
                _ => continue,
            };
            struct_made.replace_by_fields(self, var, escape, &mut assigned, supply);
        }
    }

    /// Returns the one reference in `all` that is no field use of `made`, if the allocation can move to it: it runs at most once
    /// for each run of the binding, and no field use runs after it: none follows it, and none has it as an operand.
    fn escape(&self, made: &Made<'id, 'gc>, all: &[Id<'id>]) -> Option<Id<'id>> {
        let used: HashSet<Id<'id>> = made.uses.iter().filter_map(|&(id, _)| match self[id] {
            Node::Intrinsic(_, args) => self[args].first().copied(),
            _ => None,
        }).collect();
        let mut others = all.iter().filter(|id| !used.contains(id));
        let escape = *others.next()?;
        // The parents of the nodes of the binding's frame, outside any lambda. A node with two parents is not a tree.
        let mut parents = HashMap::default();
        let mut tree = true;
        for id in self.frame(made.binder) {
            self.children(id, |child| tree &= parents.insert(child, id).is_none());
        }
        if !tree || !parents.contains_key(&escape) || !made.uses.iter().all(|(id, _)| parents.contains_key(id)) {
            return None;
        }
        let uses: HashSet<Id<'id>> = made.uses.iter().map(|&(id, _)| id).collect();
        let mut child = escape;
        while child != made.binder {
            let parent = *parents.get(&child)?;
            // A use whose operand is the escape, such as a `table-ref` whose default passes the table on, runs after it.
            if uses.contains(&parent) {
                return None;
            }
            for later in self.later(parent, child) {
                if self.deep(later).any(|id| uses.contains(&id)) {
                    return None;
                }
            }
            child = parent;
        }
        Some(escape)
    }

    /// Returns the children of `parent` that may run after its child `child`. A call's arguments may run in any order.
    fn later(&self, parent: Id<'id>, child: Id<'id>) -> Vec<Id<'id>> {
        match self[parent] {
            Node::If(test, then, other) if child == test => vec![then, other],
            Node::Switch(index, arms, other) if child == index => self[arms].iter().copied().chain([other]).collect(),
            Node::Seq(first, second) if child == first => vec![second],
            Node::Guard(_, _, body, handler) if child == body => vec![handler],
            Node::If(..) | Node::Switch(..) | Node::Seq(..) | Node::Guard(..) | Node::Set(..) | Node::Outside(..) => Vec::new(),
            Node::Let(binds, body) => {
                let inits: Vec<Id<'id>> = self[binds].iter().filter_map(|&bind| if let Bind::Val(_, init) = bind {
                    Some(init)
                } else {
                    None
                }).collect();
                let after = inits.iter().position(|&init| init == child).map_or(inits.len(), |at| at + 1);
                inits[after..].iter().copied().chain((child != body).then_some(body)).collect()
            }
            _ => {
                let mut others = Vec::new();
                self.children(parent, |other| {
                    if other != child {
                        others.push(other);
                    }
                });
                others
            }
        }
    }

    /// Recognizes a nonfaulting field operation at `id` on a struct in `made`, returning its variable
    /// and field operation.
    fn field_use(&self, mc: &Mutation<'gc>, made: &HashMap<Var, Made<'id, 'gc>>, id: Id<'id>) -> Option<(Var, Use<'id, 'gc>)> {
        let Node::Intrinsic(Prim::Intrinsic(intrinsic), args) = self[id] else { return None };
        let args = &self[args];
        let Node::Ref(var) = self[*args.first()?] else { return None };
        let field = match (made.get(&var)?.kind, intrinsic, args.len()) {
            (Allocation::Struct(made_as), Intrinsic::StructField | Intrinsic::StructFixedField, 2) => Use::Read(self.field_index(args[1]).filter(|&position| position < made_as.fields(mc) as usize)?),
            (Allocation::Struct(made_as), Intrinsic::StructRef, 3) => Use::Read(self.typed_field(mc, made_as, args[1], args[2])?),
            (Allocation::Struct(made_as), Intrinsic::StructSet, 4) => Use::Write(self.typed_field(mc, made_as, args[1], args[2]).filter(|&position| Structs(mc).is_mutable(made_as, position))?, args[3]),
            (Allocation::Box, Intrinsic::Unbox, 1) => Use::Read(0),
            (Allocation::Box, Intrinsic::SetBox, 2) => Use::Write(0, args[1]),
            (Allocation::Table(shape, _), Intrinsic::TableRef, 3) => match self.key_position(mc, shape, args[1])? {
                Some(position) if matches!(self[args[2]], Node::Quote(_) | Node::Ref(_)) => Use::Read(position),
                Some(position) => Use::ReadAfter(position, args[2]),
                None => Use::Node(args[2]),
            },
            (Allocation::Table(shape, _), Intrinsic::TableRef, 2) => match self.key_position(mc, shape, args[1])? {
                Some(position) => Use::Read(position),
                // The read raises an error, so the table stays.
                None if shape.is_strict(mc) => return None,
                None => Use::Constant(Value::FALSE),
            },
            (Allocation::Table(shape, _), Intrinsic::DotRef, 3) => match self.key_position(mc, shape, args[1])? {
                Some(position) => Use::Read(position),
                None if shape.is_strict(mc) => return None,
                None => Use::Constant(Value::NIL),
            },
            (Allocation::Table(shape, _), Intrinsic::TableHas, 2) => Use::Constant(Value::boolean(self.key_position(mc, shape, args[1])?.is_some())),
            // A frozen table and a read-only key refuse the write, so the table stays.
            (Allocation::Table(shape, false), Intrinsic::TableSet, 3) => Use::Write(self.written_position(mc, shape, args[1])?, args[2]),
            (Allocation::Table(shape, false), Intrinsic::DotSet, 4) => Use::Write(self.written_position(mc, shape, args[1])?, args[3]),
            (Allocation::Table(shape, _), Intrinsic::TableLength, 1) => Use::Constant(Value::fixnum(i64::try_from(shape.len(mc)).ok()?)?),
            (Allocation::Table(_, frozen), Intrinsic::IsTableFrozen, 1) => Use::Constant(Value::boolean(frozen)),
            (Allocation::Table(..), Intrinsic::IsTable, 1) => Use::Constant(Value::TRUE),
            _ => return None,
        };
        Some((var, field))
    }

    /// Returns where `shape` holds the constant key at `id`: `Some(None)` if it lacks the key, and `None` if the key is not a
    /// constant.
    fn key_position(&self, mc: &Mutation<'gc>, shape: Shape<'gc>, id: Id<'id>) -> Option<Option<usize>> {
        shape.position(mc, self[id].quoted()?).ok()
    }

    /// Returns the position of the constant key at `id` if tables of `shape` have it and it is not read-only.
    fn written_position(&self, mc: &Mutation<'gc>, shape: Shape<'gc>, id: Id<'id>) -> Option<usize> {
        self.key_position(mc, shape, id)?.filter(|&position| !shape.is_locked(mc, position))
    }

    /// Returns the field index that the constant at `id` gives, if it is one.
    fn field_index(&self, id: Id<'id>) -> Option<usize> {
        usize::try_from(self[id].quoted()?.as_fixnum()?).ok()
    }

    /// Returns the field index of a typed field access of a struct made as `made_as`. The access is valid when that struct
    /// derives from the requested type and the index is in range.
    fn typed_field(&self, mc: &Mutation<'gc>, made_as: Gc<'gc, StructType>, kind: Id<'id>, field: Id<'id>) -> Option<usize> {
        let kind = self[kind].quoted()?.downcast::<StructType>(mc)?;
        self.field_index(field).filter(|&position| Structs(mc).derives(made_as, kind) && position < kind.fields(mc) as usize)
    }
}

impl<'id, 'gc> Made<'id, 'gc> {
    /// Replaces the struct bound to `var` with its fields. Creates variables for mutable fields and
    /// initializers that require evaluation; reuses other field values directly. The reference `escape`, if any, makes the struct
    /// from the fields there.
    ///
    /// The variable of a field that is set is added to `assigned`, so a struct replaced later does not copy a read of it.
    fn replace_by_fields(&self, tree: &mut L2<'id, 'gc>, var: Var, escape: Option<Id<'id>>, assigned: &mut HashSet<Var>, supply: &mut Supply) {
        let Node::Let(binds, body) = tree[self.binder] else { unreachable!("a struct's variable is bound by a let") };
        let mut binds = tree[binds].to_vec();
        let at = binds.iter().position(|bind| matches!(bind, Bind::Val(bound, _) if *bound == var)).expect("the let binds the variable");
        let (skipped, values) = tree[self.args].split_at(self.kind.skipped());
        let (skipped, values) = (skipped.to_vec(), values.to_vec());
        let set: HashSet<usize> = self.uses.iter().filter_map(|&(_, field)| if let Use::Write(position, _) = field {
            Some(position)
        } else {
            None
        }).collect();
        let (mut bound, mut fields) = (Vec::new(), Vec::with_capacity(values.len()));
        for (position, &value) in values.iter().enumerate() {
            let copyable = match tree[value] {
                Node::Quote(_) => true,
                Node::Ref(other) => !assigned.contains(&other),
                _ => false,
            };
            if copyable && !set.contains(&position) {
                fields.push(tree[value]);
            } else {
                let field = supply.fresh_var();
                if set.contains(&position) {
                    assigned.insert(field);
                }
                bound.push(Bind::Val(field, value));
                fields.push(Node::Ref(field));
            }
        }
        for &(id, field) in &self.uses {
            match field {
                Use::Read(position) => tree.set(id, fields[position]),
                Use::ReadAfter(position, first) => {
                    let read = tree.add(fields[position]);
                    tree.set(id, Node::Seq(first, read));
                }
                Use::Write(position, value) => {
                    let Node::Ref(field) = fields[position] else { unreachable!("a field that's set is a variable") };
                    tree.set(id, Node::Set(field, value));
                }
                Use::Node(node) => tree.set(id, tree[node]),
                Use::Constant(value) => tree.set(id, Node::Quote(value)),
            }
        }
        if let Some(escape) = escape {
            let parts: Vec<Id<'id>> = skipped.into_iter().chain(fields.iter().map(|&field| tree.add(field))).collect();
            let parts = tree.list(parts);
            let made = Node::Intrinsic(Prim::Intrinsic(self.kind.maker()), parts);
            if let Allocation::Table(_, true) = self.kind {
                let made = tree.add(made);
                let frozen = tree.list([made]);
                tree.set(escape, Node::Intrinsic(Prim::Intrinsic(Intrinsic::TableFreeze), frozen));
            } else {
                tree.set(escape, made);
            }
        }
        binds.splice(at..=at, bound);
        let binds = tree.list(binds);
        tree.set(self.binder, Node::Let(binds, body));
    }
}
