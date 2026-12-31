//! Tables that a region checks once for several fields.
//!
//! ```text
//! (+ (* p.x q.x) (* p.y q.y))
//! ```
//!
//! The read of `p.x` finds out that `p` is a table with a shape, and where its values are. The read of `p.y` needs only the shape, to compare it with its own
//! hint cell. Locals keep both until something can give the table another shape. Nothing moves while compiled code runs.

use std::collections::HashMap;

use crate::passes::fields::Table;
use crate::passes::l5::{Function, Inst, Val};
use crate::passes::{CompileError, Prim};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::Mutation;

use super::flow::{Flow, UNREACHED};
use super::function::Values;

/// The most tables that a region keeps at a time.
const MOST: u32 = 4;

/// The work of looking at one instruction.
const LOOK_WORK: u64 = 4;

/// How the access of one instruction uses a view.
#[derive(Clone, Copy)]
pub(super) struct Use {
    /// The view that is the table's.
    pub number: u32,
    /// Whether the locals of the view are set already.
    pub known: bool,
    /// The views that code after the access can use, a bit for each. A write that adds a key makes them invalid.
    pub live: u32,
}

/// The accesses of a function that use views, by their results.
pub(super) struct Views {
    of: HashMap<Val, Use>,
    /// The views that a region needs at most.
    pub count: u32,
}

/// The tables that have a view, with its number, the one that was read first in front.
type Known = Vec<(Table, u32)>;

impl Views {
    pub(super) fn none() -> Views {
        Views { of: HashMap::new(), count: 0 }
    }

    pub(super) fn get(&self, result: Val) -> Option<Use> {
        self.of.get(&result).copied()
    }

    pub(super) fn of(mc: &Mutation<'_>, function: &Function<'_, '_>, flow: &Flow, values: &Values<'_>) -> Result<Views, CompileError> {
        let mut views = Views::none();
        let mut upvalues = HashMap::new();
        let mut after: Vec<Known> = vec![Known::new(); flow.nodes.len()];
        for &node in &flow.order {
            let info = flow.nodes[node as usize];
            let insts = &function.blocks[info.block as usize].insts[info.start..info.end];
            mc.spend_work(LOOK_WORK * (insts.len() + flow.preds[node as usize].len()) as u64)?;
            let mut known = Known::new();
            if !flow.is_head[node as usize] {
                known = Views::before(flow, node, &after);
            }
            for inst in insts {
                match inst {
                    Inst::Upvalue(dst, index) => _ = upvalues.insert(*dst, *index),
                    Inst::Prim { dst, prim: Prim::Intrinsic(Intrinsic::TableRef | Intrinsic::TableSet), args, spread: false } if args.get(1).is_some_and(|key| values.constant(*key).is_some()) => {
                        let table = upvalues.get(&args[0]).map_or(Table::Val(args[0]), |index| Table::Upvalue(*index));
                        views.add(*dst, table, &mut known);
                    }
                    _ if inst.changes_tables() => known.clear(),
                    _ => {}
                }
            }
            after[node as usize] = known;
        }
        Ok(views)
    }

    /// Returns what every way into `node` knows.
    fn before(flow: &Flow, node: u32, after: &[Known]) -> Known {
        let mut preds = flow.preds[node as usize].iter();
        let Some(&first) = preds.next() else { return Known::new() };
        let mut known = after[first as usize].clone();
        for &pred in preds {
            known.retain(|view| after[pred as usize].contains(view));
        }
        let rank = flow.rank[node as usize];
        if flow.preds[node as usize].iter().any(|&pred| flow.rank[pred as usize] == UNREACHED || flow.rank[pred as usize] >= rank) {
            known.clear();
        }
        known
    }

    fn add(&mut self, result: Val, table: Table, known: &mut Known) {
        let found = known.iter().find(|(other, _)| *other == table).copied();
        let number = match found {
            Some((_, number)) => number,
            None => {
                if known.len() == MOST as usize {
                    known.remove(0);
                }
                let free = (0..MOST).find(|number| known.iter().all(|(_, other)| other != number)).unwrap_or(0);
                known.push((table, free));
                free
            }
        };
        self.count = self.count.max(number + 1);
        let live = known.iter().fold(0, |live, (_, number)| live | 1 << number);
        self.of.insert(result, Use { number, known: found.is_some(), live });
    }
}
