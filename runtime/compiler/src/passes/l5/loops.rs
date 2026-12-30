//! Copies loops that do arithmetic on values of unknown kinds, so that the copy can keep the numbers unboxed.
//!
//! A loop over `(+ (* x x) c)` cannot tell whether `c`, an argument or a module variable, is a flonum. If it is, every round would find out again.
//! So the block before the loop tests it once, and goes on to a copy of the loop that takes it as a flonum, or to the loop as it was:
//!
//! ```text
//! before:  if c is a flonum -> fast else -> slow
//! fast:    c' = unbox c;  jump to the copy, which uses c'
//! slow:    jump to the loop
//! ```
//!
//! A loop that counts up by 1 and ends at `(= i end)` gives no upper bound for `i`, since `i` might start above `end`. The block before it tests
//! `(<= start end)` too. Then `(= i end)` decides the same as `(>= i end)`, which the copy tests in its place and which gives the bound. Counting
//! down is the mirror image.
//!
//! The kinds are guesses from what the loop combines the values with. A wrong guess costs the tests before the loop, and runs the loop as it was. A
//! loop is copied only if more of its operations are sure to stay unboxed in the copy.

use super::facts::{Assumed, Facts, Known};
use super::*;
use crate::passes::licm::Loop;

/// The most loops that are copied in one function.
const COPIES: usize = 4;

/// The largest loop that is copied, in instructions, and in blocks.
const LOOP_INSTS: usize = 160;
const LOOP_BLOCKS: usize = 32;

/// The most kinds that are tested before a loop.
const TESTED: usize = 6;

/// The gain that a copy needs: an operation on flonums counts 2, any other 1.
const LEAST_GAIN: usize = 2;

/// How often the kinds are guessed again with those guessed before.
const ROUNDS: usize = 3;

/// A loop to copy, and what has to hold for the copy.
struct Plan {
    assumed: Assumed,
    /// Comparisons that have to hold before the loop.
    starts: std::vec::Vec<(Intrinsic, Val, Val)>,
}

/// A test for equality that ends a loop, and what it needs to decide the same as an ordering.
struct CountEnd {
    test: Val,
    /// The comparison that takes its place, and the one that has to hold for `start` and `limit` before the loop.
    ordering: Intrinsic,
    before: Intrinsic,
    start: Val,
    limit: Val,
}

/// Where values are made, as seen from one loop.
struct Inside {
    /// Whether each block is in the loop.
    blocks: std::vec::Vec<bool>,
    /// Whether each value is made in the loop.
    values: std::vec::Vec<bool>,
}

impl Inside {
    fn of(function: &Function<'_, '_>, found: &Loop) -> Inside {
        let mut inside = Inside { blocks: vec![false; function.blocks.len()], values: vec![false; function.values as usize] };
        for &block in &found.blocks {
            inside.blocks[block] = true;
            for &param in &function.blocks[block].params {
                inside.values[param.0 as usize] = true;
            }
            for inst in &function.blocks[block].insts {
                for &value in inst.defs() {
                    inside.values[value.0 as usize] = true;
                }
            }
        }
        inside
    }

    fn makes(&self, value: Val) -> bool {
        self.values[value.0 as usize]
    }
}

impl<'a, 'gc> Function<'a, 'gc> {
    /// Copies the loops of the function for which that pays, the innermost first, where most of the work is.
    pub(super) fn copy_loops(&mut self, mc: &Mutation<'gc>, arena: &'a Arena) -> Result<(), CompileError> {
        let Some(mut flow) = Flow::of(self) else { return Ok(()) };
        let mut headers = std::vec::Vec::new();
        for header in 1..self.blocks.len() {
            if flow.headers[header]
                && let Some(found) = Loop::find(self, &flow, header)
                && self.can_copy(&found)
            {
                headers.push((found.blocks.len(), header));
            }
        }
        headers.sort_unstable();
        let mut headers: std::vec::Vec<usize> = headers.into_iter().map(|(_, header)| header).collect();
        let mut copies = 0;
        while !headers.is_empty() && copies < COPIES && self.is_small() {
            let header = headers.remove(0);
            let pass = self.pass_work();
            mc.spend_work(pass)?;
            // A copy of another loop may have given the header a second way in.
            let Some(found) = Loop::find(self, &flow, header) else { continue };
            // Not a loop around one that has a copy, so no instruction is there more than twice.
            if !self.can_copy(&found) {
                continue;
            }
            let Some(plan) = self.plan(mc, &flow, &found, pass)? else { continue };
            mc.spend_work(pass.saturating_mul(4))?;
            if plan.assumed.kinds.is_empty() && plan.starts.is_empty() {
                self.order_tests(&found.blocks, &plan.assumed);
                continue;
            }
            let Some(blocks) = self.close(arena, &flow, &found) else { continue };
            self.copy(arena, &found, &blocks, &plan);
            copies += 1;
            let moved = self.reorder(arena);
            for header in &mut headers {
                *header = moved[*header];
            }
            let Some(next) = Flow::of(self) else { return Ok(()) };
            flow = next;
        }
        Ok(())
    }

    /// Returns whether the loop is small, has only instructions that may be in a function twice and that cannot run other code, and has no copy of a
    /// loop in it.
    fn can_copy(&self, found: &Loop) -> bool {
        let mut insts = 0;
        for &block in &found.blocks {
            let data = &self.blocks[block];
            insts += data.insts.len();
            for inst in &data.insts {
                if inst.is_call() || matches!(
                    inst,
                    Inst::Closures { .. } | Inst::Caught { .. } | Inst::Pin { .. } | Inst::Store { .. } | Inst::UnboxI64 { .. } | Inst::UnboxF64 { .. }
                ) {
                    return false;
                }
            }
            if matches!(data.end, End::Guard { .. }) {
                return false;
            }
        }
        insts <= LOOP_INSTS && found.blocks.len() <= LOOP_BLOCKS
    }

    /// Guesses kinds for which a copy of the loop has more operations on unboxed values, or returns `None`.
    fn plan(&self, mc: &Mutation<'gc>, flow: &Flow, found: &Loop, pass: u64) -> Result<Option<Plan>, CompileError> {
        let inside = Inside::of(self, found);
        let End::Jump(_, starts) = &self.blocks[found.before].end else { return Ok(None) };
        let nothing = Assumed::default();
        let Some(plain) = Facts::of(mc, self, flow, &nothing, pass)? else { return Ok(None) };
        let least = self.gain(&plain, found) + LEAST_GAIN;
        let mut assumed = Assumed { within: inside.blocks.clone(), ..Assumed::default() };
        let end = self.equality_end(flow, found, &inside, starts);
        let mut needed = std::vec::Vec::new();
        let mut before = std::vec::Vec::new();
        if let Some(end) = end {
            // The kinds of both ends of the count have to be sure before the loop.
            let mut are_fixnums = true;
            for value in [end.start, end.limit] {
                match plain.at(found.before, value) {
                    Known::Fixnum(..) => {}
                    Known::Unknown => {
                        if !assumed.has(value) {
                            assumed.kinds.push((value, Known::FIXNUM));
                            needed.push(value);
                        }
                    }
                    _ => are_fixnums = false,
                }
            }
            if are_fixnums {
                assumed.tests.push((end.test, end.ordering));
                if !plain.is_sure(found.before, end.before, end.start, end.limit) {
                    before.push((end.before, end.start, end.limit));
                }
            } else {
                assumed.kinds.clear();
                needed.clear();
            }
        }
        let mut facts = plain;
        for _ in 0..ROUNDS {
            mc.spend_work(pass)?;
            if !self.guess(&facts, found, &inside, starts, &needed, &mut assumed) {
                break;
            }
            let Some(next) = Facts::of(mc, self, flow, &assumed, pass)? else { return Ok(None) };
            facts = next;
        }
        if assumed.kinds.len() > TESTED {
            return Ok(None);
        }
        let Some(facts) = Facts::of(mc, self, flow, &assumed, pass)? else { return Ok(None) };
        let mut gain = self.gain(&facts, found);
        if gain < least {
            return Ok(None);
        }
        // A kind that no operation needs is not worth a test that can fail.
        let mut at = 0;
        while at < assumed.kinds.len() {
            if needed.contains(&assumed.kinds[at].0) {
                at += 1;
                continue;
            }
            let mut fewer = assumed.clone();
            fewer.kinds.remove(at);
            let Some(next) = Facts::of(mc, self, flow, &fewer, pass)? else { return Ok(None) };
            let without = self.gain(&next, found);
            if without < gain {
                at += 1;
            } else {
                (assumed, gain) = (fewer, without);
            }
        }
        Ok(Some(Plan { assumed, starts: before }))
    }

    /// Returns how much the loop gains from operations on unboxed values.
    fn gain(&self, facts: &Facts, found: &Loop) -> usize {
        let mut gain = 0;
        for &block in &found.blocks {
            for inst in &self.blocks[block].insts {
                if let Some(op) = facts.unboxed(block, inst) {
                    gain += 1 + usize::from(op.arg_rep() == Rep::F64);
                }
            }
        }
        gain
    }

    /// Adds kinds for values from before the loop to `assumed`, from the numbers that the loop combines them with. Returns whether there were any.
    fn guess(&self, facts: &Facts, found: &Loop, inside: &Inside, starts: &[Val], needed: &[Val], assumed: &mut Assumed) -> bool {
        // What each value is combined with: a flonum counts more than a fixnum, since a fixnum next to a flonum is common.
        let mut hints = Hints(vec![None; self.values as usize]);
        // A variable that starts as a flonum most likely stays one.
        for (&start, &param) in starts.iter().zip(&self.blocks[found.header].params) {
            if facts.at(found.before, start) == Known::Flonum {
                hints.add(param, Some(Rep::F64));
            }
        }
        for _ in 0..2 {
            for &block in found.blocks.iter().rev() {
                let data = &self.blocks[block];
                if let End::Jump(to, args) = &data.end
                    && inside.blocks[to.0 as usize]
                {
                    for (&arg, &param) in args.iter().zip(&self.blocks[to.0 as usize].params) {
                        hints.add(arg, hints.of(param));
                    }
                }
                for inst in data.insts.iter().rev() {
                    let Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } = inst else { continue };
                    let &[left, right] = args.as_slice() else { continue };
                    if !Facts::combines(*intrinsic) {
                        continue;
                    }
                    let mut hint = None;
                    if Facts::is_arithmetic(*intrinsic) {
                        hint = hints.of(*dst);
                    }
                    for operand in [left, right] {
                        hint = Hints::stronger(hint, Hints::from(facts.at(block, operand)));
                    }
                    hints.add(left, hint);
                    hints.add(right, hint);
                }
            }
        }
        for (&start, &param) in starts.iter().zip(&self.blocks[found.header].params) {
            hints.add(start, hints.of(param));
        }
        let mut grew = false;
        for (value, hint) in (0..).map(Val).zip(hints.0) {
            let known = match hint {
                Some(Rep::F64) => Known::Flonum,
                Some(Rep::I64) => Known::FIXNUM,
                _ => continue,
            };
            if inside.makes(value) || needed.contains(&value) {
                continue;
            }
            if let Some((_, before)) = assumed.kinds.iter_mut().find(|(assumed, _)| *assumed == value) {
                if known == Known::Flonum && *before != known {
                    *before = known;
                    grew = true;
                }
            } else if facts.known(value) == Known::Unknown {
                assumed.kinds.push((value, known));
                grew = true;
            }
        }
        grew
    }

    /// Finds the test for equality that ends the loop, if the loop counts up or down by 1 to it.
    fn equality_end(&self, flow: &Flow, found: &Loop, inside: &Inside, starts: &[Val]) -> Option<CountEnd> {
        let mut constants = HashMap::default();
        let mut made = HashMap::default();
        for inst in self.blocks.iter().flat_map(|block| block.insts.iter()) {
            match inst {
                Inst::Const(dst, value) => {
                    if let Some(number) = value.as_fixnum() {
                        constants.insert(*dst, number);
                    }
                }
                Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } => {
                    if let &[left, right] = args.as_slice() {
                        made.insert(*dst, (*intrinsic, left, right));
                    }
                }
                _ => {}
            }
        }
        for &block in &found.blocks {
            let End::Branch { test, other, .. } = self.blocks[block].end else { continue };
            let Some(&(Intrinsic::NumEq | Intrinsic::Eq, left, right)) = made.get(&test) else { continue };
            // Only the other side goes on, so every round has passed the test.
            let goes_on = other.0 as usize;
            if !inside.blocks[goes_on] || flow.preds[goes_on] != [block] {
                continue;
            }
            for (counter, limit) in [(left, right), (right, left)] {
                let Some(at) = self.blocks[found.header].params.iter().position(|&param| param == counter) else { continue };
                if inside.makes(limit) || constants.contains_key(&limit) && constants.contains_key(&starts[at]) {
                    continue;
                }
                let mut step = None;
                for &pred in &flow.preds[found.header] {
                    if !inside.blocks[pred] {
                        continue;
                    }
                    let mut here = None;
                    if flow.dominates(goes_on, pred)
                        && let End::Jump(_, args) = &self.blocks[pred].end
                        && let Some(&(intrinsic, left, right)) = made.get(&args[at])
                    {
                        here = match intrinsic {
                            Intrinsic::Add if left == counter => constants.get(&right).copied(),
                            Intrinsic::Add if right == counter => constants.get(&left).copied(),
                            Intrinsic::Sub if left == counter => constants.get(&right).map(|number| -number),
                            _ => None,
                        };
                    }
                    if here.is_none() || step.is_some_and(|step| Some(step) != here) {
                        step = None;
                        break;
                    }
                    step = here;
                }
                let (counter_first, start) = (counter == left, starts[at]);
                match step {
                    // `(= i end)` becomes `(>= i end)`, and `(= end i)` becomes `(<= end i)`.
                    Some(1) => {
                        let mut ordering = Intrinsic::Ge;
                        if !counter_first {
                            ordering = Intrinsic::Le;
                        }
                        return Some(CountEnd { test, ordering, before: Intrinsic::Le, start, limit });
                    }
                    Some(-1) => {
                        let mut ordering = Intrinsic::Le;
                        if !counter_first {
                            ordering = Intrinsic::Ge;
                        }
                        return Some(CountEnd { test, ordering, before: Intrinsic::Ge, start, limit });
                    }
                    _ => {}
                }
            }
        }
        None
    }

    /// Replaces the tests for equality in `blocks` that `assumed` has an ordering for.
    fn order_tests(&mut self, blocks: &[usize], assumed: &Assumed) {
        for &block in blocks {
            for inst in self.blocks[block].insts.iter_mut() {
                if let Inst::Prim { dst, prim, .. } = inst
                    && let Some(ordering) = assumed.test(*dst)
                {
                    *prim = Prim::Intrinsic(ordering);
                }
            }
        }
    }

    /// Returns the block through which each block after the loop takes the values of the loop: its nearest dominator, or itself, that a block of the
    /// loop dominates directly.
    fn ways_out(&self, flow: &Flow, inside: &Inside) -> std::vec::Vec<Option<usize>> {
        let mut ways: std::vec::Vec<Option<usize>> = vec![None; self.blocks.len()];
        // A dominator comes before the blocks that it dominates.
        for block in 1..self.blocks.len() {
            if inside.blocks[block] {
                continue;
            }
            ways[block] = ways[flow.idom[block]];
            if inside.blocks[flow.idom[block]] {
                ways[block] = Some(block);
            }
        }
        ways
    }

    /// Makes the blocks after the loop take the values of the loop that they use as parameters, so that two loops can lead to them. Returns the
    /// blocks to copy: those of the loop, and new ones on ways out of it. Returns `None`, with nothing changed, if that is not possible.
    fn close(&mut self, arena: &'a Arena, flow: &Flow, found: &Loop) -> Option<std::vec::Vec<usize>> {
        let inside = Inside::of(self, found);
        for wait in &self.waits {
            if wait.registers.iter().any(|&(value, _)| inside.makes(value)) {
                return None;
            }
        }
        let ways = self.ways_out(flow, &inside);
        // The values that each way out takes, in the order in which they were found.
        let mut taken: std::vec::Vec<(usize, Val)> = std::vec::Vec::new();
        for (block, way) in ways.iter().enumerate() {
            if inside.blocks[block] {
                continue;
            }
            let mut used = std::vec::Vec::new();
            self.blocks[block].each_use(|value| {
                if inside.makes(value) {
                    used.push(value);
                }
            });
            for value in used {
                let way = (*way)?;
                if !taken.contains(&(way, value)) {
                    taken.push((way, value));
                }
            }
        }
        // Where ways out meet, the blocks that lead there have to take the value too.
        let mut at = 0;
        while at < taken.len() {
            let (way, value) = taken[at];
            for &pred in &flow.preds[way] {
                if inside.blocks[pred] {
                    continue;
                }
                if !matches!(self.blocks[pred].end, End::Jump(..) | End::Branch { .. } | End::Switch { .. }) {
                    return None;
                }
                let before = ways[pred]?;
                if !taken.contains(&(before, value)) {
                    taken.push((before, value));
                }
            }
            at += 1;
        }
        let mut renamed = HashMap::default();
        for &(way, value) in &taken {
            let param = self.new_value();
            self.blocks[way].params.push(param);
            renamed.insert((way, value), param);
        }
        for (block, way) in ways.iter().enumerate() {
            let &Some(way) = way else { continue };
            self.blocks[block].each_use_mut(|value| {
                if let Some(&param) = renamed.get(&(way, *value)) {
                    *value = param;
                }
            });
        }
        let mut blocks = found.blocks.clone();
        for (way, preds) in flow.preds.iter().enumerate() {
            if ways[way] != Some(way) || !taken.iter().any(|&(other, _)| other == way) {
                continue;
            }
            for &pred in preds {
                let mut passed = arena.vec();
                for &(other, value) in &taken {
                    if other != way {
                        continue;
                    }
                    let mut arg = value;
                    if let Some(before) = ways[pred] {
                        arg = renamed[&(before, value)];
                    }
                    passed.push(arg);
                }
                if let End::Jump(_, args) = &mut self.blocks[pred].end {
                    args.extend(passed);
                    continue;
                }
                // Only a jump passes values on.
                let target = Block(way as u32);
                let between = Block(self.blocks.len() as u32);
                let mut leads = false;
                for to in self.blocks[pred].end.successors_mut() {
                    if *to == target {
                        *to = between;
                        leads = true;
                    }
                }
                if !leads {
                    // The block is there twice, since both sides of its branch led here.
                    continue;
                }
                if inside.blocks[pred] {
                    blocks.push(self.blocks.len());
                }
                let data = BlockData { params: arena.vec(), insts: arena.vec(), sites: std::vec::Vec::new(), end: End::Jump(target, passed), end_site: 0, guard: self.blocks[pred].guard };
                self.blocks.push(data);
            }
        }
        Some(blocks)
    }

    /// Adds a copy of `blocks`, which hold the loop `found`, for `plan`, and lets the block before the loop choose between the two.
    fn copy(&mut self, arena: &'a Arena, found: &Loop, blocks: &[usize], plan: &Plan) {
        let before = self.blocks[found.before].clone();
        let End::Jump(header, starts) = before.end else { return };
        let mut values: HashMap<Val, Val> = HashMap::default();
        for &(value, _) in &plan.assumed.kinds {
            let unboxed = self.new_value();
            values.insert(value, unboxed);
        }
        let mut copies = HashMap::default();
        for (at, &block) in (self.blocks.len()..).zip(blocks) {
            copies.insert(block, at);
        }
        let mut made = std::vec::Vec::new();
        for &block in blocks {
            let mut data = self.blocks[block].clone();
            for param in data.params.iter_mut() {
                *param = self.copied(&mut values, *param);
            }
            for inst in data.insts.iter_mut() {
                if let Inst::Prim { dst, prim, .. } = inst
                    && let Some(ordering) = plan.assumed.test(*dst)
                {
                    *prim = Prim::Intrinsic(ordering);
                }
                for value in inst.defs_mut() {
                    *value = self.copied(&mut values, *value);
                }
            }
            for to in data.end.successors_mut() {
                if let Some(&copy) = copies.get(&(to.0 as usize)) {
                    *to = Block(copy as u32);
                }
            }
            made.push(data);
        }
        for mut data in made {
            data.each_use_mut(|value| {
                if let Some(&copy) = values.get(value) {
                    *value = copy;
                }
            });
            self.blocks.push(data);
        }

        let guard = self.blocks[found.before].guard;
        let slow = Block(self.blocks.len() as u32);
        let mut next = slow.0 + 1;
        let jump = End::Jump(header, starts.iter().copied().collect_in(arena));
        self.blocks.push(BlockData { params: arena.vec(), insts: arena.vec(), sites: std::vec::Vec::new(), end: jump, end_site: before.end_site, guard });
        let mut at = found.before;
        for &(value, known) in &plan.assumed.kinds {
            let test = self.new_value();
            let inst = if known == Known::Flonum {
                Inst::TestFlonum { dst: test, src: value }
            } else {
                Inst::Prim { dst: test, prim: Prim::Intrinsic(Intrinsic::IsFixnum), args: [value].into_iter().collect_in(arena), spread: false }
            };
            self.blocks[at].push(inst);
            self.blocks[at].end = End::Branch { test, then: Block(next), other: slow };
            at = next as usize;
            next += 1;
            self.blocks.push(BlockData { params: arena.vec(), insts: arena.vec(), sites: std::vec::Vec::new(), end: End::Return(self.this), end_site: before.end_site, guard });
        }
        for &(value, known) in &plan.assumed.kinds {
            let (dst, src) = (values[&value], value);
            if known == Known::Flonum {
                self.blocks[at].push(Inst::UnboxF64 { dst, src });
            } else {
                self.blocks[at].push(Inst::UnboxI64 { dst, src });
            }
        }
        for &(intrinsic, left, right) in &plan.starts {
            let test = self.new_value();
            let args = [left, right].into_iter().map(|value| values.get(&value).copied().unwrap_or(value)).collect_in(arena);
            self.blocks[at].push(Inst::Prim { dst: test, prim: Prim::Intrinsic(intrinsic), args, spread: false });
            self.blocks[at].end = End::Branch { test, then: Block(next), other: slow };
            at = next as usize;
            next += 1;
            self.blocks.push(BlockData { params: arena.vec(), insts: arena.vec(), sites: std::vec::Vec::new(), end: End::Return(self.this), end_site: before.end_site, guard });
        }
        let args = starts.iter().map(|value| values.get(value).copied().unwrap_or(*value)).collect_in(arena);
        self.blocks[at].end = End::Jump(Block(copies[&found.header] as u32), args);
    }

    fn new_value(&mut self) -> Val {
        self.values += 1;
        Val(self.values - 1)
    }

    /// Returns the value of the copy for `value`, which the loop makes.
    fn copied(&mut self, values: &mut HashMap<Val, Val>, value: Val) -> Val {
        *values.entry(value).or_insert_with(|| self.new_value())
    }

    /// Puts the blocks in reverse postorder, in which each comes after those that dominate it. Returns the new number of each block.
    fn reorder(&mut self, arena: &'a Arena) -> std::vec::Vec<usize> {
        let count = self.blocks.len();
        let mut order = std::vec::Vec::with_capacity(count);
        let mut seen = vec![false; count];
        let mut stack = vec![(0, 0)];
        seen[0] = true;
        while let Some((block, next)) = stack.last_mut() {
            if let Some(to) = self.blocks[*block].end.successors().nth(*next) {
                *next += 1;
                let to = to.0 as usize;
                if !seen[to] {
                    seen[to] = true;
                    stack.push((to, 0));
                }
            } else {
                order.push(*block);
                stack.pop();
            }
        }
        order.reverse();
        let mut moved = vec![0; count];
        for (to, &from) in order.iter().enumerate() {
            moved[from] = to;
        }
        let mut old: std::vec::Vec<_> = std::mem::replace(&mut self.blocks, arena.vec()).into_iter().map(Some).collect();
        for from in order {
            let Some(mut block) = old[from].take() else { continue };
            for to in block.end.successors_mut() {
                *to = Block(moved[to.0 as usize] as u32);
            }
            self.blocks.push(block);
        }
        for guard in self.guards.iter_mut() {
            guard.handler = Block(moved[guard.handler.0 as usize] as u32);
        }
        moved
    }
}

impl<'gc> BlockData<'_, 'gc> {
    fn each_use(&self, mut visit: impl FnMut(Val)) {
        for inst in &self.insts {
            inst.each_use(&mut visit);
        }
        self.end.each_use(&mut visit);
    }

    fn each_use_mut(&mut self, mut visit: impl FnMut(&mut Val)) {
        for inst in self.insts.iter_mut() {
            inst.each_use_mut(&mut visit);
        }
        self.end.each_use_mut(&mut visit);
    }
}

impl<'a, 'gc> BlockData<'a, 'gc> {
    /// Adds an instruction that cannot fail.
    fn push(&mut self, inst: Inst<'a, 'gc>) {
        self.insts.push(inst);
        self.sites.resize(self.insts.len(), 0);
    }
}

/// Guesses of the values' kinds, as the representations that they would have.
struct Hints(std::vec::Vec<Option<Rep>>);

impl Hints {
    fn of(&self, value: Val) -> Option<Rep> {
        self.0[value.0 as usize]
    }

    fn from(known: Known) -> Option<Rep> {
        match known {
            Known::Flonum => Some(Rep::F64),
            Known::Fixnum(..) => Some(Rep::I64),
            _ => None,
        }
    }

    fn stronger(first: Option<Rep>, second: Option<Rep>) -> Option<Rep> {
        if first == Some(Rep::F64) || second.is_none() {
            first
        } else {
            second
        }
    }

    fn add(&mut self, value: Val, hint: Option<Rep>) {
        let before = &mut self.0[value.0 as usize];
        *before = Hints::stronger(*before, hint);
    }
}
