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

/// Unfolds each listed call of an import whose template holds local procedures.
pub fn run(form: &mut Form<'_, '_, '_>) -> Result<(), CompileError> {
    for &call in form.calls {
        let Callee::Import(import) = call.callee else { continue };
        let Node::App(_, args) = form.tree[call.at] else { continue };
        let args = form.tree[args].to_vec();
        let Some(inline) = import.unfolded(form.mc, args.len()) else { continue };
        let expansion = expand(form, call.at, import, inline, args, true)?;
        inline_lambdas(form.tree, expansion);
        form.replace(call.at, expansion);
    }
    Ok(())
}

/// If `root` is a `let`, puts each lambda that it binds in the place of the lambda's one call in the body, if the body uses the
/// lambda only there. The lambda's binding is removed. Making a lambda has no effect, so the other bindings are evaluated as before.
fn inline_lambdas<'id>(tree: &mut L0<'id, '_>, root: Id<'id>) {
    let Node::Let(binds, body) = tree[root] else { return };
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
        let params = tree.list(params);
        tree.set(call, Node::Let(params, inner));
    }
    if kept.len() != binds.len() {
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
