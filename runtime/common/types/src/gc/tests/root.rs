use super::*;

#[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
enum Kind<'gc> {
    Node(Gc<'gc, Node>),
    Watch(Gc<'gc, Watch>),
}

#[derive(Object)]
struct Node { n: i64, next: slot::Member<Node> }

#[derive(Object)]
struct Watch { target: slot::Weak<Node> }

#[test]
fn roots_keep_objects_across_collections_and_moves() {
    let mut arena = Arena::new(1 << 20, 1);
    let root = arena.mutate(|mc| {
        let tail = Node::new(mc, 2, None).unwrap();
        Root::new(mc, Node::new(mc, 1, Some(tail)).unwrap()).unwrap()
    });
    arena.collect_minor();
    arena.set_evacuate_all(true);
    arena.collect();
    arena.collect();
    assert_eq!(arena.objects(), 2);
    arena.mutate(|mc| {
        let head = root.get(mc).unwrap();
        assert_eq!((head.n(mc), head.next(mc).map(|n| n.n(mc))), (1, Some(2)));
    });
}

#[test]
fn dropping_every_clone_frees_the_object() {
    let mut arena = Arena::new(1 << 20, 1);
    let root = arena.mutate(|mc| {
        let node = Node::new(mc, 1, None).unwrap();
        let watch = Watch::new(mc, Some(node)).unwrap();
        mc.set_root(0, Value::object(mc, watch));
        Root::new(mc, node).unwrap()
    });
    let clone = root.clone();
    drop(root);
    arena.collect();
    fn alive(arena: &mut Arena) -> bool {
        arena.mutate(|mc| mc.root(0).downcast::<Watch>(mc).unwrap().target(mc).is_some())
    }
    assert!(alive(&mut arena), "a clone still holds it");
    drop(clone);
    arena.collect();
    assert!(!alive(&mut arena));
}

#[test]
fn another_arenas_root_is_refused() {
    let a = Arena::new(1 << 20, 1);
    let b = Arena::new(1 << 20, 1);
    let root = a.mutate(|mc| Root::new(mc, Node::new(mc, 1, None).unwrap()).unwrap());
    assert_eq!(b.mutate(|mc| root.get(mc).err()), Some(ForeignRoot));
}

/// The printer's root is apart from the program's roots, and it keeps its object as they do.
#[test]
fn the_printer_root_keeps_its_object_apart_from_the_program_roots() {
    let mut arena = Arena::new(1 << 20, 1);
    arena.mutate(|mc| {
        assert_eq!(mc.printer(), Value::NULL);
        mc.set_root(0, Value::fixnum(1).unwrap());
        mc.set_printer(Value::object(mc, Node::new(mc, 7, None).unwrap()));
    });
    arena.set_evacuate_all(true);
    arena.collect();
    assert_eq!(arena.objects(), 1);
    arena.mutate(|mc| {
        assert_eq!(mc.root(0).as_fixnum(), Some(1));
        assert_eq!(mc.printer().downcast::<Node>(mc).unwrap().n(mc), 7);
    });
}
