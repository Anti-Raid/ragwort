//! The control flow of an L5 function: predecessors, immediate dominators and loop headers. `merge` and `licm` share it.

use super::*;

/// The control flow of a function: the predecessors and the immediate dominator of each block, and the blocks that start loops.
/// Passes that keep the jumps of a function as they are share one.
pub struct Flow {
    pub preds: std::vec::Vec<std::vec::Vec<usize>>,
    pub idom: std::vec::Vec<usize>,
    /// Whether each block is a loop's header: it dominates a block that goes to it.
    pub headers: std::vec::Vec<bool>,
    /// The blocks in reverse postorder.
    pub order: std::vec::Vec<usize>,
}

impl Flow {
    /// Returns the flow of `function`, or `None` if a block can't be reached.
    pub fn of(function: &Function<'_, '_>) -> Option<Self> {
        let count = function.blocks.len();
        let mut preds = vec![std::vec::Vec::new(); count];
        for (index, block) in function.blocks.iter().enumerate() {
            for to in block.end.successors() {
                preds[to.0 as usize].push(index);
            }
        }
        let order = Flow::order(&function.blocks).ok()?;
        let idom = Flow::dominators(&order, &preds);
        let mut flow = Flow { preds, idom, headers: vec![false; count], order };
        for block in 0..count {
            flow.headers[block] = flow.preds[block].iter().any(|&pred| flow.dominates(block, pred));
        }
        Some(flow)
    }

    /// Returns whether block `above` dominates block `below`.
    pub fn dominates(&self, above: usize, mut below: usize) -> bool {
        loop {
            if below == above {
                return true;
            }
            if below == 0 {
                return false;
            }
            below = self.idom[below];
        }
    }

    /// Returns `blocks` in reverse postorder, or an error if any block is unreachable from the entry block.
    pub fn order(blocks: &[BlockData<'_, '_>]) -> Result<std::vec::Vec<usize>, String> {
        let count = blocks.len();
        let mut order = std::vec::Vec::with_capacity(count);
        let mut seen = vec![false; count];
        let mut stack = vec![(0, 0)];
        seen[0] = true;
        while let Some(&mut (block, ref mut next)) = stack.last_mut() {
            if let Some(to) = blocks[block].end.successors().nth(*next) {
                *next += 1;
                let to = to.0 as usize;
                if !seen[to] {
                    seen[to] = true;
                    stack.push((to, 0));
                }
            } else {
                order.push(block);
                stack.pop();
            }
        }
        if let Some(block) = seen.iter().position(|&reached| !reached) {
            return Err(format!("b{block} can't be reached"));
        }
        order.reverse();
        Ok(order)
    }

    /// Computes the immediate dominator of each basic block using the iterative algorithm of Cooper, Harvey,
    /// and Kennedy. `order` is the blocks' [`Flow::order`].
    pub fn dominators(order: &[usize], preds: &[impl AsRef<[usize]>]) -> std::vec::Vec<usize> {
        let count = order.len();
        let mut number = vec![0; count];
        for (i, &block) in order.iter().enumerate() {
            number[block] = i;
        }
        let mut idom: std::vec::Vec<Option<usize>> = vec![None; count];
        idom[0] = Some(0);
        let mut changed = true;
        while changed {
            changed = false;
            for &block in &order[1..] {
                let mut new: Option<usize> = None;
                for &pred in preds[block].as_ref() {
                    if idom[pred].is_none() {
                        continue;
                    }
                    new = Some(match new {
                        None => pred,
                        Some(mut current) => {
                            let mut pred = pred;
                            while pred != current {
                                while number[pred] > number[current] {
                                    pred = idom[pred].expect("processed");
                                }
                                while number[current] > number[pred] {
                                    current = idom[current].expect("processed");
                                }
                            }
                            pred
                        }
                    });
                }
                if new.is_some() && idom[block] != new {
                    idom[block] = new;
                    changed = true;
                }
            }
        }
        idom.into_iter().map(|dominator| dominator.expect("every block reached")).collect()
    }
}
