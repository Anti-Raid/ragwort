//! Expands the calls of the module's struct procedures, such as a constructor or a field accessor, into the operations that they do.
//! See [`Unit::struct_call`](crate::module::Unit).

use super::Form;
use super::inline::{Build, Slots, read};
use crate::ir::l0::{Callee, Id, Node};
use crate::module::Unit;

/// Expands each listed call of a struct procedure of the module.
///
/// If the procedure's variable may be undefined when the call runs, the expansion reads the variable first. The call then fails the
/// same way an ordinary call would.
pub fn run(form: &mut Form<'_, '_, '_>) {
    let Some(unit) = form.unit else { return };
    for &call in form.calls {
        let Callee::Variable(slot) = call.callee else { continue };
        expand_call(form, unit, call.at, slot);
    }
}

/// Expands the call `at` of the struct procedure in variable `slot`, if it has a template for the call's number of arguments.
/// Returns whether it did.
pub(super) fn expand_call<'id, 'gc>(form: &mut Form<'_, 'id, 'gc>, unit: &Unit<'_, 'gc>, at: Id<'id>, slot: u32) -> bool {
    let Node::App(_, args) = form.tree[at] else { return false };
    let args = form.tree[args].to_vec();
    let Some(procedure) = unit.struct_call(slot, args.len()) else { return false };
    let (inline, _, check) = procedure.parts();
    let site = form.tree.site(at);
    form.tree.at(site);
    // The template reads the struct's type, which is a constant.
    let reads = inline.slots().map(|read| (read, unit.place(read), unit.constant(read))).collect();
    let mut build = Build::new(form, Slots::Own(reads), false);
    let mut expansion = inline.expand(&mut build, args);
    if let Some(place) = check {
        let binds = [(form.supply.fresh_var(), read(form.tree, place))];
        let binds = form.tree.list(binds);
        expansion = form.tree.add(Node::Let(binds, expansion));
    }
    form.replace(at, expansion);
    true
}
