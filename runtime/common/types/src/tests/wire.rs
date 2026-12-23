use ragwort_common_types::Wire;

use super::{Reader, Writer};

mod narrow {
    use ragwort_common_types::Wire;

    #[derive(Wire)]
    pub struct Inner {
        pub x: u8,
    }

    #[derive(Wire)]
    pub struct Outer {
        pub inner: Inner,
        pub rest: Vec<Inner>,
    }
}

mod wide {
    use ragwort_common_types::Wire;

    #[derive(Wire)]
    pub struct Inner {
        pub x: u16,
    }

    #[derive(Wire)]
    pub struct Outer {
        pub inner: Inner,
        pub rest: Vec<Inner>,
    }
}

#[derive(Wire, Debug, PartialEq)]
enum Tree {
    Leaf(u8),
    Node(Box<[Tree]>),
}

#[test]
fn a_shape_changes_when_the_shape_of_a_field_type_does() {
    assert_ne!(narrow::Inner::SHAPE, wide::Inner::SHAPE);
    assert_ne!(narrow::Outer::SHAPE, wide::Outer::SHAPE);
}

#[test]
fn a_type_that_holds_itself_has_a_shape_and_reads_back() {
    assert_ne!(Tree::SHAPE, 0);
    let tree = Tree::Node(Box::new([Tree::Leaf(1), Tree::Node(Box::new([Tree::Leaf(2)]))]));
    let mut out = Writer::new();
    tree.write(&mut out);
    let bytes = out.finish();
    assert_eq!(Tree::read(&mut Reader::new(&bytes, &())), Ok(tree));
}

#[test]
fn every_fault_reads_back() {
    use ragwort_common_num::NumError;
    use ragwort_common_string::StrError;

    use crate::fault::{Argument, Expected, Fault};
    let argument = Argument { position: 2, expected: Expected::Table, element: true };
    let mut faults = super::PLAIN_FAULTS.to_vec();
    faults.extend([Fault::Num(NumError::NotInteger), Fault::Str(StrError::NotUtf8), Fault::WrongArgument(argument), Fault::ArgumentOutOfRange(argument)]);
    for fault in faults {
        let mut out = Writer::new();
        fault.write(&mut out);
        let bytes = out.finish();
        assert_eq!(Fault::read(&mut Reader::new(&bytes, &())), Ok(fault));
    }
    // Each fault without data is written with its place in the list.
    for (place, fault) in super::PLAIN_FAULTS.iter().enumerate() {
        let mut out = Writer::new();
        fault.write(&mut out);
        assert_eq!(out.finish().first().copied(), Some(place as u8));
    }
}
