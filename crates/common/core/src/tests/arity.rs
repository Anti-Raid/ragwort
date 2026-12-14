use super::*;

#[test]
fn an_arity_survives_its_encoding() {
    let optional = Shape { required: 1, optional: 2, rest: false };
    assert_eq!(Shape::of(optional.encode().unwrap()), optional);
    assert_eq!((0..5).map(|count| optional.takes(count)).collect::<Vec<_>>(), [false, true, true, true, false]);
    let rest = Shape { required: 0, optional: 4, rest: true };
    assert_eq!(Shape::of(rest.encode().unwrap()), rest);
    assert_eq!(Shape { required: 3, optional: 0, rest: false }.encode(), Some(3));
    assert_eq!(Shape { required: 3, optional: 0, rest: true }.encode(), Some(-4));
    // The counts of a shape with optional parameters have 16 bits each.
    assert_eq!(Shape { required: 0, optional: 1 << 16, rest: false }.encode(), None);
}

#[test]
fn the_clauses_of_a_procedure_are_described_by_their_counts() {
    fn described(shapes: &[(u64, bool)]) -> String {
        let shapes: Vec<Shape> = shapes.iter().map(|&(required, rest)| Shape { required, optional: 0, rest }).collect();
        ExpectedArity::union(&shapes).to_string()
    }
    assert_eq!(described(&[(1, false), (3, false)]), "expected 1 or 3");
    assert_eq!(described(&[(0, false), (2, false), (4, false)]), "expected 0, 2 or 4");
    assert_eq!(described(&[(0, false), (2, false), (4, true)]), "expected 0, 2 or at least 4");
    assert_eq!(described(&[(2, false), (4, true)]), "expected 2 or at least 4");
    assert_eq!(described(&[(1, false), (3, true)]), "expected 1 or at least 3");
    assert_eq!(described(&[(1, false), (2, false)]), "expected 1 or 2");
    // A rest clause covers the counts of the clauses after it.
    assert_eq!(described(&[(2, false), (1, true)]), "expected at least 1");
    assert_eq!(described(&[(1, false), (40, false), (2, true)]), "expected at least 1");
    // A count past those that a bit mask lists makes a range.
    assert_eq!(described(&[(1, false), (40, false)]), "expected 1 to 40");
    assert_eq!(described(&[]), "takes no number of arguments");
    // One shape is described as an ordinary procedure is.
    assert_eq!(ExpectedArity::from(Shape { required: 1, optional: 2, rest: false }).to_string(), "expected 1 to 3");
    let shapes = [Shape { required: 0, optional: 0, rest: false }, Shape { required: 2, optional: 0, rest: false }, Shape { required: 4, optional: 0, rest: true }];
    let expected = ExpectedArity::union(&shapes);
    assert_eq!((0..7).map(|count| expected.takes(count)).collect::<Vec<_>>(), [true, false, true, false, true, true, true]);
}
