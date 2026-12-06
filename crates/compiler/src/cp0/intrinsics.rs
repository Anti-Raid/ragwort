//! The rules of intrinsic operations, as cp0 applies them. See [`ragwort_vm_core::simplify`].
//!
//! cp0 shows a rule what it knows about each argument, and turns the [`Rewrite`] it returns into code. Each expression that the
//! rewrite uses becomes a slot. A slot is an argument, or an argument of an argument that the rewrite takes apart. The slots are in
//! the order the call evaluates them. A slot is placed in one of three ways:
//!
//! - A constant or an unassigned variable is copied to each use.
//! - A slot used once is placed at its use, if that keeps the order of the slots.
//! - Any other slot is bound to a new variable before the rewrite. An unused slot with an effect is bound too, so it still runs.
//!
//! A slot without effects keeps its order too, because it may read a variable that a later slot assigns.

use ragwort_vm_core::IntrinsicRef;
use ragwort_vm_core::simplify::{self, Callee, Part, Rewrite, Simplify};

use super::*;

/// How many rewrites deep cp0 simplifies the calls of a rewrite again.
pub(super) const MAX_RULE_DEPTH: usize = 8;
/// How many rewrites cp0 applies in one form.
pub(super) const RULE_BUDGET: usize = 4096;

/// What an argument of a call is, for a rule.
enum Source<'d, 'gc> {
    Plain,
    Constant(Value<'gc>),
    /// A call that can be dropped, with its arguments.
    Call(Callee, Vec<Id<'d>>),
    /// A variable bound to a call that makes an object. Each argument of the call is a constant or an unassigned variable.
    Bound(Callee, Vec<Node<'d, 'gc>>),
}

/// How a rewrite reaches the arguments of one argument that it takes apart.
enum Opened<'d, 'gc> {
    /// It does not take the argument apart.
    No,
    /// The argument is a call. Its arguments are slots of their own, and the call does not run. A use of the whole argument makes
    /// the call from those slots.
    Split(Callee, usize),
    /// The argument is a variable bound to a call. A use of an argument of the call copies it.
    Known(Vec<Node<'d, 'gc>>),
}

/// An expression that a rewrite uses.
struct Slot<'d> {
    expr: Id<'d>,
    uses: usize,
    home: Home,
}

/// Where the uses of a slot find its value.
#[derive(Clone, Copy)]
enum Home {
    /// The first use takes the expression. Later uses copy it, which only a constant or a variable has.
    Expr { taken: bool },
    Var(Var),
}

/// A step of the evaluation of a rewrite.
enum Event {
    Slot(usize),
    /// A call, which may fault.
    Call,
}

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    /// Simplifies a call of `intrinsic` with the optimized arguments `args`. The operation's rule may rewrite it. Otherwise a call of
    /// a [`Traits::FOLD`](ragwort_vm_core::Traits::FOLD) operation with constant arguments runs now.
    pub(super) fn intrinsic_call(&mut self, intrinsic: IntrinsicRef, args: Vec<Id<'d>>) -> Id<'d> {
        let def = intrinsic.def();
        if let Some(rule) = def.rule
            && self.rule_depth < MAX_RULE_DEPTH
            && self.rule_budget > 0
        {
            let sources = self.sources(&args);
            let mut constants = Vec::with_capacity(sources.len());
            for source in &sources {
                constants.push(self.part_constants(source));
            }
            let mut known = Vec::with_capacity(sources.len());
            for (source, parts) in sources.iter().zip(&constants) {
                known.push(match source {
                    Source::Plain => simplify::Known::Unknown,
                    Source::Constant(value) => simplify::Known::Constant(*value),
                    Source::Call(callee, _) | Source::Bound(callee, _) => simplify::Known::Made { callee: *callee, parts },
                });
            }
            let mut fuel = Fuel { run: FOLD_FUEL, rest: 0 };
            let rewrite = rule(&mut Simplify::new(self.mc, intrinsic, &known, &mut fuel));
            if let Some(rewrite) = rewrite
                && rewrite.fits(&known)
                && !remakes(&rewrite, &sources)
            {
                self.rule_budget -= 1;
                return self.rewritten(&rewrite, args, sources);
            }
        }
        if def.is_pure_foldable()
            && let Some(values) = self.all_constants(&args)
        {
            // A call that faults, or runs out of fuel, is left to fault when it runs.
            let mut fuel = Fuel { run: FOLD_FUEL, rest: 0 };
            if let Ok(value) = intrinsic.run(self.mc, &values, &mut fuel) {
                return self.quote(value);
            }
        }
        self.ran(Prim::Intrinsic(intrinsic));
        self.make(Prim::Intrinsic(intrinsic), args)
    }

    /// Returns what each of the arguments `args` is.
    fn sources(&self, args: &[Id<'d>]) -> Vec<Source<'d, 'gc>> {
        let mut sources = Vec::with_capacity(args.len());
        for &arg in args {
            let source = match self.out[arg] {
                Node::Quote(value) => Source::Constant(value),
                // A call that reads the state of the running task is not taken apart. Made again later, it could read other state.
                Node::Intrinsic(prim, parts) if prim.is_discardable() && !prim.is_dynamic() && let Some(callee) = callee_of(prim) => Source::Call(callee, self.out[parts].to_vec()),
                Node::Ref(var) => self.bound_source(var),
                _ => Source::Plain,
            };
            sources.push(source);
        }
        sources
    }

    /// Returns what variable `var` is bound to, if it is a call that makes an object.
    fn bound_source(&self, var: Var) -> Source<'d, 'gc> {
        if let Some(&[head, tail]) = self.known_pairs.get(&var) {
            return Source::Bound(Callee::Core(CoreIntrinsic::Cons), vec![head, tail]);
        }
        match self.known_made.get(&var) {
            Some((callee, parts)) => Source::Bound(*callee, parts.clone()),
            None => Source::Plain,
        }
    }

    /// Returns the arguments of the call that `source` is, each if it is a constant.
    fn part_constants(&self, source: &Source<'d, 'gc>) -> Vec<Option<Value<'gc>>> {
        let mut constants = Vec::new();
        match source {
            Source::Call(_, parts) => {
                for &part in parts {
                    constants.push(quoted(self.out[part]));
                }
            }
            Source::Bound(_, nodes) => {
                for &node in nodes {
                    constants.push(quoted(node));
                }
            }
            Source::Plain | Source::Constant(_) => {}
        }
        constants
    }

    /// Returns the values of `args` if every one is a constant.
    fn all_constants(&self, args: &[Id<'d>]) -> Option<Vec<Value<'gc>>> {
        let mut values = Vec::with_capacity(args.len());
        for &arg in args {
            values.push(quoted(self.out[arg])?);
        }
        Some(values)
    }

    /// Records the facts of a new variable `var` bound to `init`: the arguments of a call that makes an object, if each is a
    /// constant or an unassigned variable.
    pub(super) fn remember_made(&mut self, var: Var, init: Id<'d>) {
        let Node::Intrinsic(prim, parts) = self.out[init] else { return };
        if !self.out[parts].iter().all(|&part| self.copyable(part)) {
            return;
        }
        let mut nodes = Vec::with_capacity(self.out[parts].len());
        for &part in &self.out[parts] {
            nodes.push(self.out[part]);
        }
        match (prim, nodes.as_slice()) {
            (Prim::Core(CoreIntrinsic::Cons), &[head, tail]) => {
                self.known_pairs.insert(var, [head, tail]);
            }
            (Prim::Intrinsic(intrinsic), _) if intrinsic.def().constructs() => {
                self.known_made.insert(var, (Callee::Intrinsic(intrinsic), nodes));
            }
            _ => {}
        }
    }

    /// Returns the code of `rewrite`, for a call with the arguments `args` that are `sources`. See the [module documentation](self).
    fn rewritten(&mut self, rewrite: &Rewrite<'gc>, args: Vec<Id<'d>>, sources: Vec<Source<'d, 'gc>>) -> Id<'d> {
        let parts = rewrite.parts();
        let mut opens = vec![false; args.len()];
        for part in parts {
            if let Part::Part { arg, .. } = *part {
                opens[arg] = true;
            }
        }
        let mut slots = Vec::new();
        let mut first_slot = Vec::with_capacity(args.len());
        let mut opened = Vec::with_capacity(args.len());
        for ((arg, source), opens) in args.into_iter().zip(sources).zip(opens) {
            first_slot.push(slots.len());
            match source {
                Source::Call(callee, parts) if opens => {
                    opened.push(Opened::Split(callee, parts.len()));
                    for part in parts {
                        slots.push(Slot { expr: part, uses: 0, home: Home::Expr { taken: false } });
                    }
                }
                Source::Bound(_, nodes) if opens => {
                    opened.push(Opened::Known(nodes));
                    slots.push(Slot { expr: arg, uses: 0, home: Home::Expr { taken: false } });
                }
                _ => {
                    opened.push(Opened::No);
                    slots.push(Slot { expr: arg, uses: 0, home: Home::Expr { taken: false } });
                }
            }
        }
        let events = events(rewrite, &opened, &first_slot);
        for event in &events {
            if let Event::Slot(slot) = *event {
                slots[slot].uses += 1;
            }
        }
        let prefix = self.place(&mut slots, &events);
        let mut built: Vec<Id<'d>> = Vec::with_capacity(parts.len());
        for part in parts {
            let id = match *part {
                Part::Arg(arg) => match opened[arg] {
                    Opened::Split(callee, count) => {
                        let mut operands = Vec::with_capacity(count);
                        for slot in &mut slots[first_slot[arg]..first_slot[arg] + count] {
                            operands.push(self.use_slot(slot));
                        }
                        self.make(prim_of(callee), operands)
                    }
                    Opened::No | Opened::Known(_) => self.use_slot(&mut slots[first_slot[arg]]),
                },
                Part::Constant(value) => self.quote(value),
                // `Rewrite::fits` checked that the argument is known to be made by a call, so `opened` holds its arguments.
                Part::Part { arg, index } => match &opened[arg] {
                    Opened::Known(nodes) => {
                        let node = nodes[index];
                        self.out.add(node)
                    }
                    Opened::Split(..) | Opened::No => self.use_slot(&mut slots[first_slot[arg] + index]),
                },
                Part::Call { callee, first, count } => {
                    let mut operands = Vec::with_capacity(count);
                    for &operand in rewrite.operands(first, count) {
                        operands.push(built[operand]);
                    }
                    self.rule_depth += 1;
                    let id = self.opt_intrinsic(prim_of(callee), operands);
                    self.rule_depth -= 1;
                    id
                }
            };
            built.push(id);
        }
        let value = *built.last().expect("a rewrite has a part");
        if prefix.is_empty() {
            return value;
        }
        let binds = self.out.list(prefix);
        self.out.add(Node::Let(binds, value))
    }

    /// Chooses the home of each slot, and returns the bindings that run before the rewrite, in order.
    fn place(&mut self, slots: &mut [Slot<'d>], events: &[Event]) -> Vec<Bind<'d>> {
        let mut effects = Vec::with_capacity(slots.len());
        let mut copied = Vec::with_capacity(slots.len());
        for slot in slots.iter() {
            effects.push(!self.out.is_pure(self.mc, slot.expr));
            copied.push(self.copyable(slot.expr));
        }
        // A slot used once stays at its use if nothing that may fault runs before it in the rewrite, and the slots placed this way
        // run in their order.
        let mut inline = vec![false; slots.len()];
        let mut blocked = false;
        let mut last = None;
        for event in events {
            match *event {
                Event::Call => blocked = true,
                Event::Slot(slot) => {
                    if !copied[slot] && slots[slot].uses == 1 && !blocked && last.is_none_or(|last| slot > last) {
                        inline[slot] = true;
                        last = Some(slot);
                    }
                }
            }
        }
        // The bindings run first. If one comes after a slot left in the rewrite, the rewrite would reorder them.
        if let Some(first) = inline.iter().position(|&inlined| inlined)
            && (first..slots.len()).any(|slot| !copied[slot] && !inline[slot] && (slots[slot].uses > 0 || effects[slot]))
        {
            inline.fill(false);
        }
        let mut prefix = Vec::new();
        for (index, slot) in slots.iter_mut().enumerate() {
            if copied[index] {
                continue;
            }
            if slot.uses == 0 {
                if effects[index] {
                    prefix.push(Bind::Val(self.supply.fresh_var(), slot.expr));
                }
                continue;
            }
            if inline[index] {
                continue;
            }
            let var = self.supply.fresh_var();
            prefix.push(Bind::Val(var, slot.expr));
            self.remember_made(var, slot.expr);
            slot.home = Home::Var(var);
        }
        prefix
    }

    /// Returns the code of one use of `slot`.
    fn use_slot(&mut self, slot: &mut Slot<'d>) -> Id<'d> {
        match slot.home {
            Home::Var(var) => self.out.add(Node::Ref(var)),
            Home::Expr { taken: false } => {
                slot.home = Home::Expr { taken: true };
                slot.expr
            }
            Home::Expr { taken: true } => {
                let node = self.out[slot.expr];
                self.out.add(node)
            }
        }
    }
}

/// Returns the steps of evaluating `rewrite` in order: the slots it reads and the calls it makes.
fn events(rewrite: &Rewrite<'_>, opened: &[Opened<'_, '_>], first_slot: &[usize]) -> Vec<Event> {
    let parts = rewrite.parts();
    let mut events = Vec::new();
    let mut todo = vec![(parts.len() - 1, false)];
    while let Some((part, expanded)) = todo.pop() {
        match parts[part] {
            Part::Call { first, count, .. } => {
                if expanded {
                    events.push(Event::Call);
                } else {
                    todo.push((part, true));
                    for &operand in rewrite.operands(first, count).iter().rev() {
                        todo.push((operand, false));
                    }
                }
            }
            Part::Arg(arg) => match opened[arg] {
                Opened::Split(_, count) => {
                    for slot in first_slot[arg]..first_slot[arg] + count {
                        events.push(Event::Slot(slot));
                    }
                    events.push(Event::Call);
                }
                Opened::No | Opened::Known(_) => events.push(Event::Slot(first_slot[arg])),
            },
            Part::Part { arg, index } => {
                if let Opened::Split(..) = opened[arg] {
                    events.push(Event::Slot(first_slot[arg] + index));
                }
            }
            Part::Constant(_) => {}
        }
    }
    events
}

/// Returns whether `rewrite` takes apart an argument that is a call, and also uses the whole argument more than once. cp0 would
/// make the call again for each use, so the uses would not be the same object.
fn remakes(rewrite: &Rewrite<'_>, sources: &[Source<'_, '_>]) -> bool {
    let mut opens = vec![false; sources.len()];
    let mut wholes = vec![0usize; sources.len()];
    for part in rewrite.parts() {
        match *part {
            Part::Part { arg, .. } => opens[arg] = true,
            Part::Arg(arg) => wholes[arg] += 1,
            Part::Constant(_) | Part::Call { .. } => {}
        }
    }
    let mut remakes = false;
    for (index, source) in sources.iter().enumerate() {
        if let Source::Call(..) = source
            && opens[index]
            && wholes[index] > 1
        {
            remakes = true;
        }
    }
    remakes
}

/// Returns the operation that `prim` calls, if it is a core intrinsic or an intrinsic.
fn callee_of(prim: Prim) -> Option<Callee> {
    match prim {
        Prim::Core(intrinsic) => Some(Callee::Core(intrinsic)),
        Prim::Intrinsic(intrinsic) => Some(Callee::Intrinsic(intrinsic)),
        Prim::Request(_) | Prim::Slot(..) => None,
    }
}

fn prim_of(callee: Callee) -> Prim {
    match callee {
        Callee::Core(intrinsic) => Prim::Core(intrinsic),
        Callee::Intrinsic(intrinsic) => Prim::Intrinsic(intrinsic),
    }
}

/// Returns the value of `node` if it is a constant.
fn quoted<'gc>(node: Node<'_, 'gc>) -> Option<Value<'gc>> {
    match node {
        Node::Quote(value) => Some(value),
        _ => None,
    }
}
