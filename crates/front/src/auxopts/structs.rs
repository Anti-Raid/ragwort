//! Expands the calls of the module's struct procedures, such as a constructor or a field accessor, into the operations that they do.
//! See [`Unit::struct_call`](crate::module::Unit).

use super::Form;
use super::inline::{Build, Slots, read};
use crate::ir::l0::{Callee, Node};

/// Expands each listed call of a struct procedure of the module.
///
/// If the procedure's variable may be undefined when the call runs, the expansion reads the variable first. The call then fails the
/// same way an ordinary call would.
pub fn run(form: &mut Form<'_, '_, '_>) {
    let Some(unit) = form.unit else { return };
    for &call in form.calls {
        let Callee::Variable(slot) = call.callee else { continue };
        let Node::App(_, args) = form.tree[call.at] else { continue };
        let args = form.tree[args].to_vec();
        let Some(procedure) = unit.struct_call(slot, args.len()) else { continue };
        let (inline, kind, check) = procedure.parts();
        let site = form.tree.site(call.at);
        form.tree.at(site);
        // The template of a struct procedure holds no string. So its expansion cannot fail.
        let mut build = Build { mc: form.mc, slots: Slots::Kind(kind), tree: form.tree, supply: form.supply, lines: None, unfolding: false, failed: false };
        let mut expansion = inline.expand(&mut build, args);
        if let Some(place) = check {
            let binds = [(form.supply.fresh_var(), read(form.tree, place))];
            let binds = form.tree.list(binds);
            expansion = form.tree.add(Node::Let(binds, expansion));
        }
        form.replace(call.at, expansion);
    }
}
