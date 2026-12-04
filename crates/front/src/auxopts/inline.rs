//! Expands the calls of procedures that have inline templates. See [`Inline`].
//!
//! A procedure that an import names has its template in the export. A procedure of the module has one if an earlier form defined it,
//! and nothing assigns its variable. Until the module is settled, the call checks that the variable still holds the procedure that
//! the template was made from.
//!
//! A template that holds local procedures is expanded by [`unfold`](super::unfold) instead.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Symbols;
use ragwort_vm::Intrinsic;

use super::Form;
use crate::hash::HashMap;
use crate::ir::l0::{Callee, Function, Id, L0, Node, Span};
use crate::ir::{Sites, Supply};
use crate::module::{Import, Inline, Target, Unit, interned};
use crate::{CompileError, Place, Position, Prim, SlotOp, Var};

/// Expands each listed call of a procedure that has an inline template. A call of a struct procedure of the module is left to
/// [`structs`](super::structs).
///
/// With `wrappers_only`, it expands only the calls of imports whose template is a wrapper (see `Inline::is_wrapper`).
///
/// Returns the expanded calls of the module's own procedures, each with the plain call that it stands for. The plain call is in no
/// tree. An inline template is built with the plain calls.
pub fn run<'id, 'gc>(form: &mut Form<'_, 'id, 'gc>, wrappers_only: bool) -> Result<HashMap<Id<'id>, Id<'id>>, CompileError> {
    let mut plain = HashMap::default();
    for &call in form.calls {
        let Node::App(callee, args) = form.tree[call.at] else { continue };
        let count = form.tree[args].len();
        let expansion = match call.callee {
            Callee::Import(import) => match import.inlined(form.mc, count) {
                Some(inline) if !wrappers_only || inline.is_wrapper() => {
                    let args = form.tree[args].to_vec();
                    expand(form, call.at, import, inline, args, false)?
                }
                _ => continue,
            },
            Callee::Variable(slot) => {
                let Some(unit) = form.unit.filter(|_| !wrappers_only) else { continue };
                if unit.struct_call(slot, count).is_some() {
                    continue;
                }
                let Some((inline, closure)) = unit.own_inline(slot, count) else { continue };
                let own = Own { slot, inline, closure, callee, args };
                own_call(form, unit, call.at, own, &mut plain)?
            }
        };
        form.replace(call.at, expansion);
    }
    Ok(plain)
}

/// Expands the call `at` of `import` with the arguments `args` from the template `inline`. `unfolding` is set by
/// [`unfold`](super::unfold).
///
/// Unless the template is a thin wrapper, the call is recorded as an inlined call. An error in the expansion then has a traceback entry with the imported procedure's name. The entry shows the line of the failing operation if the template knows it, and the position of the call otherwise.
pub(super) fn expand<'id, 'gc>(form: &mut Form<'_, 'id, 'gc>, at: Id<'id>, import: Import<'gc>, inline: &Inline, args: Vec<Id<'id>>, unfolding: bool) -> Result<Id<'id>, CompileError> {
    let strings = Strings::new(form.mc);
    let name = Symbols::of_arena(form.mc)?.intern_str(&strings, import.name).map_err(|_| CompileError::OutOfMemory)?.value(form.mc);
    expand_from(form, at, Some(name), Slots::Of(import), inline, args, unfolding)
}

/// A call of a procedure of the module that has an inline template.
struct Own<'i, 'id, 'gc> {
    /// The procedure's variable.
    slot: u32,
    inline: &'i Inline,
    /// The closure that the call checks for, if the module is not settled. See [`Unit::own_inline`].
    closure: Option<Value<'gc>>,
    /// The call's callee and arguments.
    callee: Id<'id>,
    args: Span<'id, Id<'id>>,
}

/// Expands the call `at` of the module's own procedure in variable `slot`.
///
/// Without `closure`, the call is the template's expansion. With it, the expansion runs only if the callee is that closure. Otherwise
/// the variable was assigned, and the call goes ahead:
///
/// ```text
/// (f a)   =>   (let ((g f) (x a)) (if (eq? g 'closure) body[x] (g x)))
/// ```
///
/// The expansion is recorded with the plain call in `plain`.
fn own_call<'id, 'gc>(form: &mut Form<'_, 'id, 'gc>, unit: &Unit<'_, 'gc>, at: Id<'id>, own: Own<'_, 'id, 'gc>, plain: &mut HashMap<Id<'id>, Id<'id>>) -> Result<Id<'id>, CompileError> {
    let Own { slot, inline, closure, callee, args: call_args } = own;
    let reads = inline.slots().map(|read| (read, unit.place(read), unit.constant(read))).collect();
    let args = form.tree[call_args].to_vec();
    let name = form.slot_name(slot);
    let Some(closure) = closure else {
        // The plain call shares the argument nodes with the expansion. Only a template reads it.
        let callee = read(form.tree, unit.place(slot));
        let call = form.tree.add(Node::App(callee, call_args));
        let expansion = expand_from(form, at, name, Slots::Own(reads), inline, args, false)?;
        plain.insert(at, call);
        return Ok(expansion);
    };
    let callee_var = form.fresh_var();
    let mut binds = vec![(callee_var, callee)];
    let mut held = Vec::with_capacity(args.len());
    for arg in args {
        let var = form.fresh_var();
        binds.push((var, arg));
        held.push(var);
    }
    let expansion_args = held.iter().map(|&var| form.tree.add(Node::Ref(var))).collect();
    let expansion = expand_from(form, at, name, Slots::Own(reads), inline, expansion_args, false)?;
    let tree = &mut *form.tree;
    let function = tree.add(Node::Ref(callee_var));
    let expected = tree.add(Node::Quote(closure));
    let operands = tree.list([function, expected]);
    let test = tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Eq), operands));
    let function = tree.add(Node::Ref(callee_var));
    let call_args: Vec<Id<'id>> = held.iter().map(|&var| tree.add(Node::Ref(var))).collect();
    let call_args = tree.list(call_args);
    let call = tree.add(Node::App(function, call_args));
    let guard = tree.add(Node::If(test, expansion, call));
    plain.insert(guard, call);
    let binds = tree.list(binds);
    Ok(tree.add(Node::Let(binds, guard)))
}

/// Returns the bindings of the parameters of `function` to `args`, and the body of `function`, if `function` is a lambda with plain
/// parameters that takes that many arguments. A call of it is then the same as a `let` of the bindings around the body.
pub(super) fn plain_call<'id>(tree: &L0<'id, '_>, function: Id<'id>, args: &[Id<'id>]) -> Option<(Vec<(Var, Id<'id>)>, Id<'id>)> {
    let Node::Lambda(fun) = tree[function] else { return None };
    let fun = tree[fun];
    let params = &tree[fun.params];
    if fun.optional != 0 || fun.refused != 0 || fun.rest.is_some() || params.len() != args.len() {
        return None;
    }
    Some((params.iter().copied().zip(args.iter().copied()).collect(), fun.body))
}

/// Builds a read of `place`.
pub(super) fn read<'id>(tree: &mut L0<'id, '_>, place: Place) -> Id<'id> {
    match place {
        Place::Local(var) => tree.add(Node::Ref(var)),
        Place::Slot { slot, checked } => {
            let op = if checked {
                SlotOp::LoadChecked
            } else {
                SlotOp::Load
            };
            let none = tree.list([]);
            tree.add(Node::Intrinsic(Prim::Slot(op, slot), none))
        }
    }
}

/// Expands `inline` for the call `at` with the arguments `args`. `slots` says how the template's reads of module variables are built.
/// The call is recorded as an inlined call of the procedure `name`, so that a traceback shows it. A call of an import's thin wrapper is
/// not recorded, and neither is a call without a name. A procedure of the module itself is always recorded, so that none of the
/// program's own procedures goes missing from a traceback.
fn expand_from<'id, 'gc>(
    form: &mut Form<'_, 'id, 'gc>,
    at: Id<'id>,
    name: Option<Value<'gc>>,
    slots: Slots<'gc>,
    inline: &Inline,
    args: Vec<Id<'id>>,
    unfolding: bool,
) -> Result<Id<'id>, CompileError> {
    let mc = form.mc;
    let call = form.tree.site(at);
    let mut lines = None;
    let recorded = matches!(slots, Slots::Own(_)) || !inline.is_wrapper();
    let sites = &mut form.names.sites;
    form.tree.at(call);
    if recorded
        && let Some(name) = name
    {
        let strings = Strings::new(mc);
        let inlined = sites.inline(name, call);
        let (site, file) = match inline.origin() {
            // A position whose source is a string holds a line number in `offset`, not a byte offset.
            Some((file, line)) => {
                let file = string::from_str(&strings, file).map_err(|_| CompileError::OutOfMemory)?.value();
                (sites.add_in(Position { source: file, offset: line }, inlined), Some(file))
            }
            None => match sites.get(call) {
                Some(site) => (sites.add_in(site.at, inlined), None),
                None => (0, None),
            },
        };
        form.tree.at(site);
        lines = file.map(|file| Lines { sites, file, inlined, definition: site, last: (0, site) });
    }
    let mut build = Build { mc, slots, tree: form.tree, supply: form.supply, lines, unfolding, failed: false };
    let id = inline.expand(&mut build, args);
    if build.failed {
        return Err(CompileError::OutOfMemory);
    }
    form.tree.at(call);
    Ok(id)
}

/// The expansion of a module-variable read in an inline template.
pub(super) enum Slots<'gc> {
    /// The current value of the variable in the module that exports the import.
    Of(Import<'gc>),
    /// The struct's type object. It is the only module variable that the template of a struct procedure reads.
    Kind(Value<'gc>),
    /// A read of the variable of the module being compiled, through the place given for each slot that the template reads. A variable
    /// whose value is a known constant, such as a struct type, comes with that value.
    Own(Vec<(u32, Place, Option<Value<'gc>>)>),
}

/// Builds the expansion of an inline template as `L0` nodes.
pub(super) struct Build<'x, 'id, 'gc> {
    pub(super) mc: &'x Mutation<'gc>,
    pub(super) slots: Slots<'gc>,
    pub(super) tree: &'x mut L0<'id, 'gc>,
    pub(super) supply: &'x mut Supply,
    /// Assigns source lines to the operations of a recorded inlined call. It is `None` for a call that is not recorded, and the whole expansion then keeps the position of the call.
    pub(super) lines: Option<Lines<'x, 'gc>>,
    /// Whether the template is unfolded. Its local procedures are then built, and the expansion keeps only what the call evaluates.
    /// See [`unfold`](super::unfold).
    pub(super) unfolding: bool,
    /// Whether a string constant of the template could not be made, for lack of memory.
    pub(super) failed: bool,
}

/// Creates the source sites for the operations of one inlined call. Each site holds a line in the file that defines the procedure.
pub(super) struct Lines<'x, 'gc> {
    sites: &'x mut Sites<'gc>,
    /// The name of the file that defines the procedure, as a string value.
    file: Value<'gc>,
    /// The number of the inlined call that these sites belong to.
    inlined: u32,
    /// The site for the line where the procedure's definition starts. An operation whose own line is unknown uses this site.
    definition: u32,
    /// The line and the site of the most recently created site. The next operation on the same line reuses it.
    last: (u32, u32),
}

impl<'id, 'gc> Target<'gc> for Build<'_, 'id, 'gc> {
    type Expr = Id<'id>;

    fn line(&mut self, line: u32) {
        let Some(lines) = &mut self.lines else { return };
        let site = if line == 0 {
            lines.definition
        } else if line == lines.last.0 {
            lines.last.1
        } else {
            let site = lines.sites.add_in(Position { source: lines.file, offset: line }, lines.inlined);
            lines.last = (line, site);
            site
        };
        self.tree.at(site);
    }

    fn fresh(&mut self) -> Var {
        self.supply.fresh_var()
    }

    fn quote(&mut self, value: Value<'gc>) -> Id<'id> {
        self.tree.add(Node::Quote(value))
    }

    fn text(&mut self, text: &str) -> Id<'id> {
        let made = string::from_str(&Strings::new(self.mc), text);
        if made.is_err() {
            self.failed = true;
        }
        let value = made.map_or(Value::FALSE, |made| made.value());
        self.tree.add(Node::Quote(value))
    }

    fn symbol(&mut self, name: &str, keyword: bool) -> Id<'id> {
        let value = interned(self.mc, name, keyword);
        if value.is_none() {
            self.failed = true;
        }
        self.tree.add(Node::Quote(value.unwrap_or(Value::FALSE)))
    }

    fn local(&mut self, var: Var) -> Id<'id> {
        self.tree.add(Node::Ref(var))
    }

    fn slot(&mut self, slot: u32) -> Id<'id> {
        let value = match self.slots {
            Slots::Of(import) => import.variable(self.mc, slot).expect("a template expands only when its module's variables are defined"),
            Slots::Kind(kind) => kind,
            Slots::Own(ref reads) => {
                // A struct type or a variant without fields is a constant.
                if let Some(&(_, _, Some(value))) = reads.iter().find(|&&(read, _, _)| read == slot) {
                    return self.tree.add(Node::Quote(value));
                }
                let checked = reads.iter().any(|&(read, place, _)| read == slot && matches!(place, Place::Slot { checked: true, .. }));
                let op = if checked {
                    SlotOp::LoadChecked
                } else {
                    SlotOp::Load
                };
                let none = self.tree.list([]);
                return self.tree.add(Node::Intrinsic(Prim::Slot(op, slot), none));
            }
        };
        self.tree.add(Node::Quote(value))
    }

    fn bind(&mut self, binds: Vec<(Var, Id<'id>)>, body: Id<'id>) -> Id<'id> {
        let binds = self.tree.list(binds);
        self.tree.add(Node::Let(binds, body))
    }

    /// When unfolding, keeps only the branch that a constant test selects.
    fn branch(&mut self, test: Id<'id>, then: Id<'id>, other: Id<'id>) -> Id<'id> {
        if self.unfolding
            && let Node::Quote(value) = self.tree[test]
        {
            return if value.is_false() {
                other
            } else {
                then
            };
        }
        self.tree.add(Node::If(test, then, other))
    }

    fn switch(&mut self, index: Id<'id>, arms: Vec<Id<'id>>, other: Id<'id>) -> Id<'id> {
        let arms = self.tree.list(arms);
        self.tree.add(Node::Switch(index, arms, other))
    }

    fn guard(&mut self, var: Var, traced: bool, body: Id<'id>, handler: Id<'id>) -> Id<'id> {
        self.tree.add(Node::Guard(var, traced, body, handler))
    }

    /// When unfolding, answers `null?` of a constant at once, so that a test of an empty rest list selects a branch.
    fn prim(&mut self, prim: Prim, args: Vec<Id<'id>>) -> Id<'id> {
        if self.unfolding
            && let (Prim::Intrinsic(Intrinsic::IsNull), [arg]) = (prim, args.as_slice())
            && let Node::Quote(value) = self.tree[*arg]
        {
            let answer = if value == Value::NULL {
                Value::TRUE
            } else {
                Value::FALSE
            };
            return self.tree.add(Node::Quote(answer));
        }
        let args = self.tree.list(args);
        self.tree.add(Node::Intrinsic(prim, args))
    }

    fn apply(&mut self, prim: Prim, args: Vec<Id<'id>>) -> Id<'id> {
        let args = self.tree.list(args);
        self.tree.add(Node::ApplyIntrinsic(prim, args))
    }

    /// When unfolding, a lambda called with as many arguments as it has parameters becomes a `let`.
    fn call(&mut self, function: Id<'id>, args: Vec<Id<'id>>) -> Id<'id> {
        if self.unfolding
            && let Some((binds, body)) = plain_call(self.tree, function, &args)
        {
            let binds = self.tree.list(binds);
            return self.tree.add(Node::Let(binds, body));
        }
        let args = self.tree.list(args);
        self.tree.add(Node::App(function, args))
    }

    fn procedures(&mut self, procedures: Vec<(Var, Vec<Var>, Id<'id>)>, body: Id<'id>) -> Id<'id> {
        let mut binds = Vec::with_capacity(procedures.len());
        for (var, params, procedure) in procedures {
            let id = self.supply.fresh_lambda();
            let params = self.tree.list(params);
            let fun = self.tree.function(Function { id, optional: 0, refused: 0, params, rest: None, body: procedure });
            binds.push((var, self.tree.add(Node::Lambda(fun))));
        }
        let binds = self.tree.list(binds);
        self.tree.add(Node::Letrec(binds, body))
    }

    fn is_constant(&self, expr: &Id<'id>) -> bool {
        matches!(self.tree[*expr], Node::Quote(_))
    }

    fn copy(&mut self, expr: &Id<'id>) -> Id<'id> {
        let node = self.tree[*expr];
        self.tree.add(node)
    }
}
