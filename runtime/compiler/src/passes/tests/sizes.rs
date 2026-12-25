//! Tests of the size of nodes.

/// The passes build tables of many nodes, so a node must stay small.
#[test]
fn nodes_stay_small() {
    assert!(size_of::<crate::passes::ir::l2::Node<'static, 'static>>() <= 40, "{}", size_of::<crate::passes::ir::l2::Node<'static, 'static>>());
}
