//! Applies intrinsic simplification rules during `cp0` (see [`ragwort_vm_core::simplify`]).
//!
//! Each argument (or sub-argument of an unpacked constructor call) becomes an ordered slot placed
//! in one of three ways while preserving evaluation order (pure slots may still read mutable
//! variables assigned by later slots):
//!
//! - Constants and unassigned variables are copied directly to each use.
//! - Single-use slots are inlined at their use site if evaluation order is preserved.
//! - All other slots (including unused effectful slots) are bound to fresh `let` temporaries upfront.

use ragwort_vm_core::{IntrinsicRef, Traits};
use ragwort_vm_core::simplify::{self, Callee, Part, Rewrite, Simplify};

use ragwort_types::bytevector::AnyBytevector;
use ragwort_types::pair::Pair;
use ragwort_types::vector::AnyVector;

use super::*;

/// Maximum recursive depth for re-simplifying calls produced by an intrinsic rewrite.
pub(super) const MAX_RULE_DEPTH: usize = 8;
/// Maximum intrinsic rewrites applied per top-level form.
pub(super) const RULE_BUDGET: usize = 4096;

/// Known provenance of a call argument exposed to simplification rules.
enum Source<'d, 'gc> {
    Plain,
    Constant(Value<'gc>),
    /// Discardable call expression with its arguments.
    Call(Callee, Vec<Id<'d>>),
    /// Variable bound to a constructing call whose arguments are copyable.
    Bound(Callee, Vec<Node<'d, 'gc>>),
}

/// How a rewrite accesses sub-arguments of an unpacked argument.
enum Opened<'d, 'gc> {
    /// Argument is not unpacked.
    No,
    /// Inline call unpacked into individual slots (eliding the original call; whole-argument uses reconstruct it).
    Split(Callee, usize),
    /// Variable bound to a known call; sub-argument uses copy directly from its recorded nodes.
    Known(Vec<Node<'d, 'gc>>),
}

/// Expression slot tracked for placement during rewrite emission.
struct Slot<'d> {
    expr: Id<'d>,
    uses: usize,
    home: Home,
}

/// Storage strategy for a [`Slot`].
#[derive(Clone, Copy)]
enum Home {
    /// Emitted inline on first use; duplicated on subsequent uses (only for copyable expressions).
    Expr { taken: bool },
    Var(Var),
}

/// Evaluation event in a rewrite body, used to check slot ordering against faulting calls.
enum Event {
    Slot(usize),
    /// Potentially faulting call.
    Call,
}

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    /// Simplifies a call to `intrinsic` with optimized `args` via its rule or [`Traits::FOLD`](ragwort_vm_core::Traits::FOLD) constant folding.
    pub(super) fn intrinsic_call(&mut self, intrinsic: IntrinsicRef, args: Vec<Id<'d>>) -> Id<'d> {
        match self.simplified(Callee::Intrinsic(intrinsic), args) {
            Ok(made) => made,
            Err(args) => {
                self.ran(Prim::Intrinsic(intrinsic));
                self.make(Prim::Intrinsic(intrinsic), args)
            }
        }
    }

    /// Simplifies a call of `callee` with optimized `args` by its rule, or folds it if its arguments are constants. Returns the
    /// arguments if neither applies.
    pub(super) fn simplified(&mut self, callee: Callee, args: Vec<Id<'d>>) -> Result<Id<'d>, Vec<Id<'d>>> {
        let (rule, traits) = match callee {
            Callee::Core(intrinsic) => (intrinsic.rule(), intrinsic.traits()),
            Callee::Intrinsic(intrinsic) => (intrinsic.def().rule, intrinsic.def().flags()),
        };
        if self.passes.contains(Cp0Passes::REWRITE)
            && let Some(rule) = rule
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
            let rewrite = rule(&mut Simplify::new(self.mc, callee, &known, &mut fuel));
            if let Some(rewrite) = rewrite
                && rewrite.fits(&known)
                && !remakes(&rewrite, &sources)
            {
                self.rule_budget -= 1;
                return Ok(self.rewritten(&rewrite, args, sources));
            }
        }
        if self.passes.contains(Cp0Passes::FOLD)
            && traits.contains(Traits::FOLD)
            && let Some(values) = self.all_constants(&args)
            && (traits.is_stable() || fixed(self.mc, &values))
        {
            // Leave faulting or out-of-fuel calls to run at runtime.
            let mut fuel = Fuel { run: FOLD_FUEL, rest: 0 };
            let ran = match callee {
                Callee::Core(intrinsic) => intrinsic.run(self.mc, &values, &mut fuel),
                Callee::Intrinsic(intrinsic) => intrinsic.run(self.mc, &values, &mut fuel),
            };
            if let Ok(value) = ran {
                return Ok(self.quote(value));
            }
        }
        Err(args)
    }

    /// Classifies each argument expression into a [`Source`].
    fn sources(&self, args: &[Id<'d>]) -> Vec<Source<'d, 'gc>> {
        let mut sources = Vec::with_capacity(args.len());
        for &arg in args {
            let source = match self.out[arg] {
                Node::Quote(value) => Source::Constant(value),
                // Do not unpack dynamic calls; reconstructing them later could observe different task state.
                Node::Intrinsic(prim, parts) if prim.is_discardable() && !prim.is_dynamic() && let Some(callee) = callee_of(prim) => Source::Call(callee, self.out[parts].to_vec()),
                Node::Ref(var) => self.bound_source(var),
                _ => Source::Plain,
            };
            sources.push(source);
        }
        sources
    }

    /// Returns [`Source::Bound`] if `var` is bound to a known constructing call, else [`Source::Plain`].
    fn bound_source(&self, var: Var) -> Source<'d, 'gc> {
        if !self.passes.contains(Cp0Passes::FACTS) {
            return Source::Plain;
        }
        if let Some(&[head, tail]) = self.known_pairs.get(&var) {
            return Source::Bound(Callee::Core(CoreIntrinsic::Cons), vec![head, tail]);
        }
        match self.known_made.get(&var) {
            Some((callee, parts)) => Source::Bound(*callee, parts.clone()),
            None => Source::Plain,
        }
    }

    /// Extracts constant values (if any) for each sub-argument of `source`.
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

    /// Returns all constant values of `args`, or `None` if any argument is non-constant.
    fn all_constants(&self, args: &[Id<'d>]) -> Option<Vec<Value<'gc>>> {
        let mut values = Vec::with_capacity(args.len());
        for &arg in args {
            values.push(quoted(self.out[arg])?);
        }
        Some(values)
    }

    /// Records `var = init` in `known_pairs` or `known_made` when `init` is a constructing call with copyable arguments.
    pub(super) fn remember_made(&mut self, var: Var, init: Id<'d>) {
        let Node::Intrinsic(prim, parts) = self.out[init] else { return };
        if !self.out[parts].iter().all(|&part| self.copyable(part)) {
            return;
        }
        match (prim, &self.out[parts]) {
            (Prim::Core(CoreIntrinsic::Cons), &[head, tail]) => {
                self.known_pairs.insert(var, [self.out[head], self.out[tail]]);
            }
            (Prim::Intrinsic(intrinsic), parts) if intrinsic.def().constructs() => {
                let mut nodes = Vec::with_capacity(parts.len());
                for &part in parts {
                    nodes.push(self.out[part]);
                }
                self.known_made.insert(var, (Callee::Intrinsic(intrinsic), nodes));
            }
            _ => {}
        }
    }

    /// Materializes `rewrite` for `args` and their `sources` (see [module documentation](self)).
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
                // `Rewrite::fits` guarantees this argument comes from a known call.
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

    /// Assigns each slot's [`Home`] and returns any upfront `let` bindings in evaluation order.
    fn place(&mut self, slots: &mut [Slot<'d>], events: &[Event]) -> Vec<Bind<'d>> {
        let mut effects = Vec::with_capacity(slots.len());
        let mut copied = Vec::with_capacity(slots.len());
        for slot in slots.iter() {
            effects.push(!self.out.is_pure(self.mc, slot.expr));
            copied.push(self.copyable(slot.expr));
        }
        // Inline a single-use slot only if no faulting call precedes it and inlined slots stay in index order.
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
        // Prefix bindings evaluate before the body; cancel inlining if any later slot needs a prefix binding.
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

    /// Emits one use of `slot`.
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

/// Records slot reads and calls in evaluation order for `rewrite`.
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

/// Returns `true` if `rewrite` both unpacks a `Source::Call` argument and reuses the whole argument
/// more than once (which would duplicate the call and break object identity).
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

/// Extracts a [`Callee`] if `prim` is a core or value intrinsic.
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

/// The most values that [`fixed`] looks at.
const MAX_FIXED_PARTS: usize = 256;

/// Returns whether nothing can change `values`, however deep. Such a value is a list or an immutable vector of such values,
/// an immutable bytevector, or a value without parts.
///
/// The answer is `false` for a value with more than [`MAX_FIXED_PARTS`] parts.
pub(super) fn fixed<'gc>(mc: &Mutation<'gc>, values: &[Value<'gc>]) -> bool {
    let mut todo = values.to_vec();
    let mut seen = 0;
    while let Some(value) = todo.pop() {
        seen += 1;
        if seen > MAX_FIXED_PARTS {
            return false;
        }
        match Kind::of(value) {
            Kind::Number | Kind::String | Kind::Null | Kind::Symbol | Kind::Boolean | Kind::Keyword | Kind::Char | Kind::Void | Kind::Nil | Kind::None => {}
            Kind::Pair => {
                let Some(pair) = Pair::of(value) else { return false };
                todo.extend([pair.head(mc), pair.tail(mc)]);
            }
            Kind::Vector => {
                let Some(AnyVector::Immutable(vector)) = AnyVector::of(value) else { return false };
                let vector = AnyVector::Immutable(vector);
                for index in 0..vector.len(mc) {
                    todo.extend(vector.get(mc, index));
                }
            }
            Kind::Bytevector => {
                if AnyBytevector::of(value).is_none_or(|bytes| bytes.is_mutable() || bytes.is_external()) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}
