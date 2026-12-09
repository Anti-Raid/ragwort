//! Unfolds calls of imports whose templates hold local procedures.
//!
//! Most templates are expanded by [`inline`](super::inline). A template that holds a `letrec` of procedures, such as the loop of
//! `for-each`, is expanded here instead:
//!
//! ```text
//! (for-each (lambda (x) (show x)) xs)
//!   =>   (let ((ys xs))
//!          (letrec ((each (lambda (ys) (if (null? ys) (void) (let ((_ (let ((x (car ys))) (show x)))) (each (cdr ys)))))))
//!            (each ys)))
//! ```
//!
//! A lambda argument that the expansion calls once, with the right number of arguments, takes the place of that call. Its body
//! becomes part of the loop, so the loop makes no closure and calls nothing. The body is then also part of the code around the call.
//! A `call/cc` whose continuation the body calls can become a block, as it does for a named `let`. See [`escapes`](super::escapes).
//!
//! An expansion keeps only what the call evaluates: an `if` whose test is a constant keeps one branch. A `for-each` with one list
//! keeps only the loop for one list.

use super::Form;
use super::inline::{expand, plain_call};
use crate::CompileError;
use crate::Var;
use crate::ir::l0::{Callee, Id, L0, Node, Span};
use crate::ir::Origins;

/// Unfolds each listed call of an import whose template holds local procedures.
pub fn run(form: &mut Form<'_, '_, '_>) -> Result<(), CompileError> {
    for &call in form.calls {
        let Callee::Import(import) = call.callee else { continue };
        let Node::App(_, args) = form.tree[call.at] else { continue };
        let args = form.tree[args].to_vec();
        let Some(inline) = import.unfolded(form.mc, args.len()) else { continue };
        let expansion = expand(form, call.at, import, inline, args, true)?;
        inline_lambdas(form.tree, Some(form.names), expansion, false);
        form.replace(call.at, expansion);
    }
    Ok(())
}

/// If `root` is a `let`, puts each lambda that it binds in the place of the lambda's one call in the body, if the body uses the
/// lambda only there. The lambda's binding is removed. Making a lambda has no effect, so the other bindings are evaluated as before.
///
/// With `closures`, it does this only if the body is a lambda: an expansion that makes a closure, as `or/c` does.
///
/// With `names`, the body of a lambda that an expansion made moves into that expansion's inlined call (see [`Described::made`](crate::ir::Described::made)).
/// Without, the lambda's body is put in another lambda, so it stays code of a lambda.
pub(super) fn inline_lambdas<'id, 'gc>(tree: &mut L0<'id, 'gc>, mut names: Option<&mut Origins<'gc>>, root: Id<'id>, closures: bool) {
    let Node::Let(binds, body) = tree[root] else { return };
    if closures && !matches!(tree[body], Node::Lambda(_)) {
        return;
    }
    let binds = tree[binds].to_vec();
    let mut kept = Vec::with_capacity(binds.len());
    for &(var, init) in &binds {
        let Some((call, args)) = called_once(tree, body, var) else {
            kept.push((var, init));
            continue;
        };
        let args = tree[args].to_vec();
        let Some((params, inner)) = plain_call(tree, init, &args) else {
            kept.push((var, init));
            continue;
        };
        if let Some(names) = names.as_deref_mut()
            && let Node::Lambda(fun) = tree[init]
        {
            let made = names.get(tree[fun].id).made;
            if made != 0 {
                let ids: Vec<Id<'id>> = tree.frame(inner).collect();
                for id in ids {
                    let moved = names.sites.within(tree.site(id), made);
                    tree.set_site(id, moved);
                }
            }
        }
        let params = tree.list(params);
        tree.set(call, Node::Let(params, inner));
    }
    if kept.is_empty() {
        let (node, site) = (tree[body], tree.site(body));
        tree.set(root, node);
        tree.set_site(root, site);
    } else if kept.len() != binds.len() {
        let kept = tree.list(kept);
        tree.set(root, Node::Let(kept, body));
    }
}

/// Returns the call of `var` in `body` and its arguments, if `body` uses `var` exactly once, as the procedure of that call.
fn called_once<'id>(tree: &L0<'id, '_>, body: Id<'id>, var: Var) -> Option<(Id<'id>, Span<'id, Id<'id>>)> {
    let (mut uses, mut calls) = (0, Vec::new());
    for id in tree.deep(body) {
        match tree[id] {
            Node::Ref(used) | Node::Set(used, _) if used == var => uses += 1,
            Node::App(callee, args) if matches!(tree[callee], Node::Ref(used) if used == var) => calls.push((id, args)),
            _ => {}
        }
    }
    match calls.as_slice() {
        &[call] if uses == 1 => Some(call),
        _ => None,
    }
}
