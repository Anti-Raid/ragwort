//! Expands the calls of procedures that have inline templates. See [`Inline`].
//!
//! A procedure that an import names has its template in the export. A procedure of the module has one if an earlier form defined it,
//! and nothing assigns its variable. Until the module is settled, the call checks that the variable still holds the procedure that
//! the template was made from.
//!
//! A template that holds local procedures is expanded by [`unfold`](super::unfold) instead.
//!
//! An expansion can call a procedure that has a template too: a variable of the module, an import, or a variable of the import's
//! module that its interface keeps a template for. Such a call is expanded in turn, up to `MAX_NESTING` levels deep. The calls
//! expanded in one listed call's expansion copy at most `MAX_INLINE` template nodes together, as much as one template holds. A
//! procedure that calls itself is not expanded inside its own expansion.
//!
//! In an expansion that makes a closure, a lambda that the expansion binds and calls once takes the place of its call. So
//! `(or/c string? (and/c integer? positive?))` expands to one lambda.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Symbols;
use ragwort_vm_core::CoreIntrinsic;

use super::Form;
use crate::hash::HashMap;
use crate::ir::l0::{Callee, Clause, Id, L0, Node, Span};
use crate::ir::{Sites, Supply};
use crate::module::{Frame, Import, Inline, Line, Target, Unit, interned};
use crate::{CompileError, Place, Position, Prim, SlotOp, Var};

/// How many levels deep the calls in expansions are expanded.
const MAX_NESTING: u32 = 3;


/// A call that an expansion makes of a procedure that may have a template.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Nested<'gc> {
    Import(Import<'gc>),
    /// A variable of the module being compiled.
    Own(u32),
}

impl Nested<'_> {
    /// Returns whether both name the same procedure.
    fn same(self, other: Self) -> bool {
        match (self, other) {
            (Self::Own(slot), Self::Own(other)) => slot == other,
            (Self::Import(import), Self::Import(other)) => import.module == other.module && import.export.slot == other.export.slot,
            _ => false,
        }
    }
}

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
                    expand_nested(form, call.at, import, inline, args, false)?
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
        let (expansion, nested) = expansion;
        super::unfold::inline_lambdas(form.tree, None, expansion, true);
        form.replace(call.at, expansion);
        let made = match call.callee {
            Callee::Import(import) => Nested::Import(import),
            Callee::Variable(slot) => Nested::Own(slot),
        };
        expand_inner(form, call.at, expansion, made, nested, wrappers_only, &mut plain)?;
    }
    Ok(plain)
}

/// Expands the calls `nested` that the expansion `expansion` of a call of `made` holds. `at` is the node that the expansion was
/// put in. See [`MAX_NESTING`].
fn expand_inner<'id, 'gc>(
    form: &mut Form<'_, 'id, 'gc>,
    at: Id<'id>,
    expansion: Id<'id>,
    made: Nested<'gc>,
    nested: Vec<(Id<'id>, Nested<'gc>)>,
    wrappers_only: bool,
    plain: &mut HashMap<Id<'id>, Id<'id>>,
) -> Result<(), CompileError> {
    // Each call comes with the depth of its expansion and the procedure whose expansion holds it.
    let mut todo: Vec<(Id<'id>, Nested<'gc>, u32, Nested<'gc>)> = Vec::new();
    for (call, callee) in nested {
        // The expansion's root moved to `at`.
        let call = if call == expansion {
            at
        } else {
            call
        };
        todo.push((call, callee, 1, made));
    }
    let mut room = crate::module::MAX_INLINE;
    while let Some((call, callee, depth, inside)) = todo.pop() {
        if depth > MAX_NESTING || callee.same(inside) {
            continue;
        }
        let Node::App(function, args) = form.tree[call] else { continue };
        let count = form.tree[args].len();
        let expanded = match callee {
            Nested::Import(import) => match import.inlined(form.mc, count) {
                Some(inline) if (!wrappers_only || inline.is_wrapper()) && inline.size(count) <= room => {
                    room -= inline.size(count);
                    let args = form.tree[args].to_vec();
                    expand_nested(form, call, import, inline, args, false)?
                }
                _ => continue,
            },
            Nested::Own(slot) => {
                let Some(unit) = form.unit.filter(|_| !wrappers_only) else { continue };
                // A struct procedure's template is one operation.
                if super::structs::expand_call(form, unit, call, slot) {
                    continue;
                }
                let Some((inline, closure)) = unit.own_inline(slot, count).filter(|(inline, _)| inline.size(count) <= room) else { continue };
                room -= inline.size(count);
                let own = Own { slot, inline, closure, callee: function, args };
                own_call(form, unit, call, own, plain)?
            }
        };
        let (expansion, more) = expanded;
        super::unfold::inline_lambdas(form.tree, None, expansion, true);
        form.replace(call, expansion);
        for (inner, next) in more {
            let inner = if inner == expansion {
                call
            } else {
                inner
            };
            todo.push((inner, next, depth + 1, callee));
        }
    }
    Ok(())
}

/// Expands the call `at` of `import` with the arguments `args` from the template `inline`. `unfolding` is set by
/// [`unfold`](super::unfold).
///
/// Unless the template is a thin wrapper, the call is recorded as an inlined call. An error in the expansion then has a traceback entry with the imported procedure's name. The entry shows the line of the failing operation if the template knows it, and the position of the call otherwise.
pub(super) fn expand<'id, 'gc>(form: &mut Form<'_, 'id, 'gc>, at: Id<'id>, import: Import<'gc>, inline: &Inline, args: Vec<Id<'id>>, unfolding: bool) -> Result<Id<'id>, CompileError> {
    expand_nested(form, at, import, inline, args, unfolding).map(|(expansion, _)| expansion)
}

/// As [`expand`], and also returns the calls in the expansion of procedures that may have templates.
fn expand_nested<'id, 'gc>(form: &mut Form<'_, 'id, 'gc>, at: Id<'id>, import: Import<'gc>, inline: &Inline, args: Vec<Id<'id>>, unfolding: bool) -> Result<Expanded<'id, 'gc>, CompileError> {
    let strings = Strings::new(form.mc);
    let name = Symbols::of_arena(form.mc)?.intern_str(&strings, import.name).map_err(|_| CompileError::OutOfMemory)?.value(form.mc);
    expand_from(form, at, Some(name), Slots::Of(import), inline, args, unfolding)
}

/// An expansion, with the calls in it of procedures that may have templates.
type Expanded<'id, 'gc> = (Id<'id>, Vec<(Id<'id>, Nested<'gc>)>);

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
fn own_call<'id, 'gc>(form: &mut Form<'_, 'id, 'gc>, unit: &Unit<'_, 'gc>, at: Id<'id>, own: Own<'_, 'id, 'gc>, plain: &mut HashMap<Id<'id>, Id<'id>>) -> Result<Expanded<'id, 'gc>, CompileError> {
    let Own { slot, inline, closure, callee, args: call_args } = own;
    let reads = inline.slots().map(|read| (read, unit.place(read), unit.constant(read))).collect();
    let args = form.tree[call_args].to_vec();
    let name = form.slot_name(slot);
    let Some(closure) = closure else {
        // The plain call shares the argument nodes with the expansion. Only a template reads it.
        let callee = read(form.tree, unit.place(slot));
        let call = form.tree.add(Node::App(callee, call_args));
        let expanded = expand_from(form, at, name, Slots::Own(reads), inline, args, false)?;
        plain.insert(at, call);
        return Ok(expanded);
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
    let (expansion, nested) = expand_from(form, at, name, Slots::Own(reads), inline, expansion_args, false)?;
    let tree = &mut *form.tree;
    let function = tree.add(Node::Ref(callee_var));
    let expected = tree.add(Node::Quote(closure));
    let operands = tree.list([function, expected]);
    let test = tree.add(Node::Intrinsic(Prim::Core(CoreIntrinsic::Eq), operands));
    let function = tree.add(Node::Ref(callee_var));
    let held_args: Vec<Id<'id>> = held.iter().map(|&var| tree.add(Node::Ref(var))).collect();
    let held_args = tree.list(held_args);
    let call = tree.add(Node::App(function, held_args));
    let guard = tree.add(Node::If(test, expansion, call));
    let binds = tree.list(binds);
    // The caller puts the expansion in `at`. A template made from this code calls the procedure there directly, so its expansions
    // can inline the call in turn.
    let original = tree.add(Node::App(callee, call_args));
    plain.insert(at, original);
    Ok((tree.add(Node::Let(binds, guard)), nested))
}

/// Returns the bindings of the parameters of `function` to `args`, and the body of `function`, if `function` is a lambda with plain
/// parameters that takes that many arguments. A call of it is then the same as a `let` of the bindings around the body.
pub(super) fn plain_call<'id>(tree: &L0<'id, '_>, function: Id<'id>, args: &[Id<'id>]) -> Option<(Vec<(Var, Id<'id>)>, Id<'id>)> {
    let Node::Lambda(fun) = tree[function] else { return None };
    let fun = tree.single(fun)?;
    let params = &tree[fun.params];
    if fun.optional != 0 || fun.rest.is_some() || params.len() != args.len() {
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
) -> Result<Expanded<'id, 'gc>, CompileError> {
    let mc = form.mc;
    let call = form.tree.site(at);
    let (mut lines, mut around, mut recorded_as) = (None, None, 0);
    let recorded = matches!(slots, Slots::Own(_)) || !inline.is_wrapper();
    let sites = &mut form.names.sites;
    form.tree.at(call);
    if recorded
        && let Some(name) = name
    {
        let strings = Strings::new(mc);
        let inlined = sites.inline(name, call);
        // Code in a lambda of the template is code of the lambda. Its operations without a line of their own are at the line
        // where the procedure's definition starts, or else where the call is.
        let (site, lambda_site, file) = match inline.origin() {
            // A position whose source is a string holds a line number in `offset`, not a byte offset.
            Some((file, line)) => {
                let file = string::from_str(&strings, file).map_err(|_| CompileError::OutOfMemory)?.value();
                let at = Position { source: file, offset: line };
                (sites.add_in(at, inlined), sites.add_in(at, 0), Some(file))
            }
            None => match sites.get(call) {
                Some(site) => (sites.add_in(site.at, inlined), sites.add_in(site.at, 0), None),
                None => (0, 0, None),
            },
        };
        form.tree.at(site);
        around = Some((site, lambda_site));
        recorded_as = inlined;
        let frames = inline.frames().iter().map(|frame| (frame.clone(), None)).collect();
        lines = Some(Lines { sites, file, inlined, definition: site, frames, last: ((Line::default(), false), site) });
    }
    let nested = Vec::new();
    let mut build = Build { mc, slots, tree: form.tree, supply: form.supply, known: &mut form.known, lines, around, lambdas: 0, made: Vec::new(), unfolding, failed: false, nested };
    let id = inline.expand(&mut build, args);
    if build.failed {
        return Err(CompileError::OutOfMemory);
    }
    let (nested, made) = (build.nested, build.made);
    if recorded_as != 0 {
        for lambda in made {
            form.names.made_in(lambda, recorded_as);
        }
    }
    form.tree.at(call);
    Ok((id, nested))
}

/// The expansion of a module-variable read in an inline template.
pub(super) enum Slots<'gc> {
    /// The current value of the variable in the module that exports the import.
    Of(Import<'gc>),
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
    /// The nodes known to hold an import's procedure. See [`Form::known`].
    pub(super) known: &'x mut HashMap<Id<'id>, Import<'gc>>,
    /// The calls that the expansion makes of procedures that may have templates.
    pub(super) nested: Vec<(Id<'id>, Nested<'gc>)>,
    /// For an expansion recorded as an inlined call, the default site of its operations and that of the operations of its lambdas.
    around: Option<(u32, u32)>,
    /// How many lambdas of the template the expansion is inside.
    lambdas: u32,
    /// The lambdas that the expansion made.
    made: Vec<u32>,
}

impl<'x, 'id, 'gc> Build<'x, 'id, 'gc> {
    /// Creates a builder that adds the expansion's nodes to `form`, and assigns them no source lines.
    pub(super) fn new(form: &'x mut Form<'_, 'id, 'gc>, slots: Slots<'gc>, unfolding: bool) -> Self {
        let (lines, around, made, nested) = (None, None, Vec::new(), Vec::new());
        Self { mc: form.mc, slots, tree: form.tree, supply: form.supply, known: &mut form.known, lines, around, lambdas: 0, made, unfolding, failed: false, nested }
    }

    /// Returns the procedure that `function` holds, if it may have a template.
    fn nested(&self, function: Id<'id>) -> Option<Nested<'gc>> {
        match self.tree[function] {
            Node::Intrinsic(Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), _) if matches!(self.slots, Slots::Own(_)) => Some(Nested::Own(slot)),
            Node::Quote(_) => self.known.get(&function).copied().map(Nested::Import),
            _ => None,
        }
    }
}

/// Creates the source sites for the operations of one inlined call. Each site holds a line in the file that defines the procedure.
pub(super) struct Lines<'x, 'gc> {
    sites: &'x mut Sites<'gc>,
    /// The name of the file that defines the procedure, as a string value, if known.
    file: Option<Value<'gc>>,
    /// The number of the inlined call that these sites belong to.
    inlined: u32,
    /// The site for the line where the procedure's definition starts. An operation whose own line is unknown uses this site.
    definition: u32,
    /// The template's frames. Each is recorded as an inlined call at its first operation, which gives its file and number.
    frames: Vec<(Frame, Option<(Value<'gc>, u32)>)>,
    /// The line, whether it is in a lambda, and the site of the most recently created site. The next operation there reuses it.
    last: ((Line, bool), u32),
}

impl<'gc> Lines<'_, 'gc> {
    /// Returns a new site for an operation at `line`. Code in a lambda of the template is code of the lambda, not of the inlined
    /// call. So inside a lambda, `inside` holds the lambda's default site, and the site is in no inlined call. Returns `None`
    /// without memory for a frame's name.
    fn site(&mut self, mc: &Mutation<'gc>, line: Line, inside: Option<u32>) -> Option<u32> {
        let (root, own) = match inside {
            Some(lambda_site) => (0, lambda_site),
            None => (self.inlined, self.definition),
        };
        if line.number == 0 {
            return Some(own);
        }
        let site = match self.frame(mc, line.frame, root, own)? {
            Some((file, inlined)) => self.sites.add_in(Position { source: file, offset: line.number }, inlined),
            None => own,
        };
        Some(site)
    }

    /// Returns the file and the inlined call of frame `frame`, as [`Lines::recorded`] does. Records the frame and the frames around
    /// it that are not yet recorded, under `root`. A call in the procedure's own code with no file is at `own`. Returns `None`
    /// without memory for a name.
    fn frame(&mut self, mc: &Mutation<'gc>, frame: u32, root: u32, own: u32) -> Option<Option<(Value<'gc>, u32)>> {
        // The frames from `frame` outward that are not recorded yet. A frame's call is in an earlier frame. A template from a damaged
        // image may break this, and then the call is taken to be in the procedure's own code.
        let mut chain = Vec::new();
        let mut at = frame as usize;
        while let Some((entry, None)) = self.frames.get(at.wrapping_sub(1)) {
            chain.push(at - 1);
            let outer = entry.call.frame as usize;
            if outer >= at {
                break;
            }
            at = outer;
        }
        let strings = Strings::new(mc);
        for index in chain.into_iter().rev() {
            let (entry, _) = &self.frames[index];
            let call = match self.recorded(entry.call.frame, root) {
                Some((outer, outer_inlined)) => self.sites.add_in(Position { source: outer, offset: entry.call.number }, outer_inlined),
                None => own,
            };
            let name = interned(mc, &entry.name, false)?;
            let file = string::from_str(&strings, &entry.file).ok()?.value();
            let inlined = self.sites.inline(name, call);
            self.frames[index].1 = Some((file, inlined));
        }
        Some(self.recorded(frame, root))
    }

    /// Returns the file and the inlined call of frame `frame` if it is recorded. Otherwise returns the procedure's own file, if
    /// known, under `root`.
    fn recorded(&self, frame: u32, root: u32) -> Option<(Value<'gc>, u32)> {
        match self.frames.get((frame as usize).wrapping_sub(1)) {
            Some((_, Some(made))) => Some(*made),
            _ => self.file.map(|file| (file, root)),
        }
    }
}

impl<'id, 'gc> Target<'gc> for Build<'_, 'id, 'gc> {
    type Expr = Id<'id>;

    fn line(&mut self, line: Line) {
        let Some(lines) = &mut self.lines else { return };
        let place = (line, self.lambdas > 0);
        let site = if place == lines.last.0 {
            lines.last.1
        } else {
            let inside = self.around.filter(|_| place.1).map(|(_, lambda_site)| lambda_site);
            let Some(site) = lines.site(self.mc, line, inside) else {
                self.failed = true;
                return;
            };
            lines.last = (place, site);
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
        let reads = match self.slots {
            Slots::Of(import) => {
                let value = import.variable(self.mc, slot).expect("a template expands only when its module's variables are defined");
                let id = self.tree.add(Node::Quote(value));
                // A variable that the module's interface keeps a template for may be called by the expansion.
                if let Some((name, export)) = crate::module::interface(self.mc, import.module).and_then(|interface| interface.at_slot(slot)) {
                    self.known.insert(id, Import { module: import.module, export, name });
                }
                return id;
            }
            Slots::Own(ref reads) => reads,
        };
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
        self.tree.add(Node::Intrinsic(Prim::Slot(op, slot), none))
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
            && let (Prim::Core(CoreIntrinsic::IsNull), [arg]) = (prim, args.as_slice())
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
        let nested = self.nested(function);
        let args = self.tree.list(args);
        let call = self.tree.add(Node::App(function, args));
        if let Some(nested) = nested {
            self.nested.push((call, nested));
        }
        call
    }

    fn procedures(&mut self, procedures: Vec<(Var, Vec<Var>, Id<'id>)>, body: Id<'id>) -> Id<'id> {
        let mut binds = Vec::with_capacity(procedures.len());
        for (var, params, procedure) in procedures {
            let id = self.supply.fresh_lambda();
            let params = self.tree.list(params);
            let fun = self.tree.lambda(id, Clause { optional: 0, params, rest: None, body: procedure });
            binds.push((var, self.tree.add(Node::Lambda(fun))));
        }
        let binds = self.tree.list(binds);
        self.tree.add(Node::Letrec(binds, body))
    }

    fn enter_lambda(&mut self) {
        self.lambdas += 1;
        if let Some((_, lambda_site)) = self.around {
            self.tree.at(lambda_site);
        }
    }

    fn lambda(&mut self, params: Vec<Var>, body: Id<'id>) -> Id<'id> {
        self.lambdas = self.lambdas.saturating_sub(1);
        if let Some((site, lambda_site)) = self.around {
            let site = if self.lambdas == 0 {
                site
            } else {
                lambda_site
            };
            self.tree.at(site);
        }
        let id = self.supply.fresh_lambda();
        self.made.push(id);
        let params = self.tree.list(params);
        let fun = self.tree.lambda(id, Clause { optional: 0, params, rest: None, body });
        self.tree.add(Node::Lambda(fun))
    }

    fn is_constant(&self, expr: &Id<'id>) -> bool {
        matches!(self.tree[*expr], Node::Quote(_))
    }

    fn copy(&mut self, expr: &Id<'id>) -> Id<'id> {
        let node = self.tree[*expr];
        let copy = self.tree.add(node);
        if let Some(&import) = self.known.get(expr) {
            self.known.insert(copy, import);
        }
        copy
    }
}
