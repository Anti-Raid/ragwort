use ragwort_types::gc::{Arena, Mutation, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::string::Strings;
use ragwort_types::symbol::{Symbol, Symbols};
use ragwort_types::vector::Vector;

use super::{FieldFlags, Structs, TypeFlags};
use crate::{Fault, Group, Groups, HostContext};
use crate::objects::{StructFields, StructTypeFields};

crate::builtin_structs! {
    /// The structs of a group of the tests.
    enum Shape of Shapes {
        Point = "point" { "x", "y": MUTABLE },
        Key = "key" [SEALED] { "secret": PRIVATE },
    }
}

crate::builtin_structs! {
    /// A struct with the name and the fields of [`Shape::Point`], in another group.
    enum Other of Others {
        Point = "point" { "x", "y": MUTABLE },
    }
}

/// The groups of the two lists of structs.
mod groups {
    // The tests call no operation of these groups.
    #![allow(dead_code)]

    use super::*;

    crate::group! {
        /// The group of [`Shape`].
        pub(super) enum Shapes in "shapes" number 300 structs Shape calls refuse {
            Nothing = value("nothing", 0),
        }
    }

    crate::group! {
        /// The group of [`Other`].
        pub(super) enum Others in "others" number 301 structs Other calls refuse_other {
            Nothing = value("nothing", 0),
        }
    }

    fn refuse<'gc>(_: Shapes, _: &mut HostContext<'_, 'gc>, _: impl AsRef<[Value<'gc>]>) -> Result<Value<'gc>, Fault> {
        Err(Fault::Malformed)
    }

    fn refuse_other<'gc>(_: Others, _: &mut HostContext<'_, 'gc>, _: impl AsRef<[Value<'gc>]>) -> Result<Value<'gc>, Fault> {
        Err(Fault::Malformed)
    }
}

use groups::{Others, Shapes};

fn fixnum<'gc>(number: i64) -> Value<'gc> {
    Value::fixnum(number).unwrap()
}

/// Returns a list of the symbols of `names`.
fn symbols<'gc>(mc: &Mutation<'gc>, names: &[&str]) -> Value<'gc> {
    let table = Symbols::of_arena(mc).unwrap();
    let mut list = Value::NULL;
    for name in names.iter().rev() {
        let symbol = table.intern_str(&Strings::new(mc), name).unwrap();
        list = Pairs::new(mc).cons(symbol.value(mc), list).unwrap().value(mc);
    }
    list
}

/// Returns a list of `count` zeros, the flags of fields that are neither mutable nor private.
fn plain<'gc>(mc: &Mutation<'gc>, count: usize) -> Value<'gc> {
    let mut list = Value::NULL;
    for _ in 0..count {
        list = Pairs::new(mc).cons(fixnum(0), list).unwrap().value(mc);
    }
    list
}

/// A builtin struct has one type object in an arena, made on first use with the declared name, fields and flags. It survives
/// collections, and another arena has its own.
#[test]
fn an_arena_has_one_type_for_a_builtin_struct() {
    let mut arena = Arena::new(1 << 20, 1);
    arena.mutate(|mc| {
        assert!(Vector::of(mc.builtin_structs()).is_none());
        let point = Shape::Point.kind(mc).unwrap();
        assert!(point == Shape::Point.kind(mc).unwrap());
        assert_eq!(Vector::of(mc.builtin_structs()).unwrap().items(mc).len(), 2);
        let key = Shape::Key.kind(mc).unwrap();
        assert!(key != point && point == Shape::Point.kind(mc).unwrap() && key == Shape::Key.kind(mc).unwrap());
        assert_eq!(Vector::of(mc.builtin_structs()).unwrap().items(mc).len(), 4);
        let structs = Structs(mc);
        assert!(Symbol::of(point.name(mc)).is_some() && point.name(mc) == Pairs::new(mc).elements(symbols(mc, &["point"])).next().unwrap());
        assert_eq!((point.fields(mc), point.builtin(mc), key.builtin(mc)), (2, Shape::Point.def().id(), Shape::Key.def().id()));
        assert_eq!((structs.field_flags(point, 0), structs.field_flags(point, 1)), (FieldFlags::empty(), FieldFlags::MUTABLE));
        assert_eq!((structs.type_flags(point), structs.type_flags(key)), (TypeFlags::empty(), TypeFlags::SEALED));
        assert_eq!(structs.field_named(point, Pairs::new(mc).elements(symbols(mc, &["y"])).next().unwrap(), Value::FALSE), Some(1));
        // No dot site of a program sees a private field.
        assert_eq!(structs.field_named(key, Pairs::new(mc).elements(symbols(mc, &["secret"])).next().unwrap(), Value::FALSE), None);
        mc.set_root(0, Value::object(mc, Shape::Point.make(mc, &[fixnum(1), fixnum(2)]).unwrap()));
    });
    arena.set_evacuate_all(true);
    arena.collect();
    arena.collect();
    arena.mutate(|mc| {
        let made = Shape::Point.of(mc, mc.root(0)).unwrap();
        assert!(made.kind(mc).unwrap() == Shape::Point.kind(mc).unwrap());
        assert_eq!((made.items(mc).get(0), made.items(mc).get(1)), (fixnum(1), fixnum(2)));
        assert_eq!(Vector::of(mc.builtin_structs()).unwrap().items(mc).len(), 4);
    });
    let other = Arena::new(1 << 20, 0);
    other.mutate(|mc| {
        assert!(Vector::of(mc.builtin_structs()).is_none());
        assert_eq!(Shape::Key.kind(mc).unwrap().builtin(mc), Shape::Key.def().id());
        assert_eq!(Vector::of(mc.builtin_structs()).unwrap().items(mc).len(), 2);
    });
}

/// An instance is recognised by the id of its type. A type that a program could make has none, whatever its name and fields.
/// A subtype keeps the id.
#[test]
fn a_builtin_struct_is_recognised_by_its_id() {
    let ids = [Shape::Point.def().id(), Shape::Key.def().id(), Other::Point.def().id()];
    assert!(ids[0] != ids[1] && ids[0] != ids[2] && ids[1] != ids[2]);
    assert_eq!(ids, [301 << 16, (301 << 16) | 1, 302 << 16]);
    assert_eq!((Shape::Key.def().group(), Other::Point.def().group(), Shape::GROUP, Shapes::NUMBER), (300, 301, 300, 300));
    // A group's table lists its structs.
    let listed: Vec<_> = Groups::of::<(Shapes, (Others, ()))>().iter().map(|table| table.structs.len()).collect();
    assert_eq!(listed, [2, 1]);
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let structs = Structs(mc);
        let point = Value::object(mc, Shape::Point.make(mc, &[fixnum(1), fixnum(2)]).unwrap());
        assert!(Shape::Point.of(mc, point).is_some());
        assert!(Shape::Key.of(mc, point).is_none() && Other::Point.of(mc, point).is_none());
        assert!(Shape::Point.of(mc, fixnum(1)).is_none() && Shape::Point.of(mc, Value::object(mc, Shape::Point.kind(mc).unwrap())).is_none());
        assert_eq!(Shape::Point.make(mc, &[fixnum(1)]).err(), Some(Fault::Arity));
        // The same name and fields, made as the type of a `struct` form is.
        let name = Pairs::new(mc).elements(symbols(mc, &["point"])).next().unwrap();
        let alike = structs.make_type(name, Value::FALSE, symbols(mc, &["x", "y"]), plain(mc, 2), fixnum(0), Value::FALSE).unwrap();
        assert_eq!(alike.builtin(mc), 0);
        let forged = Value::object(mc, structs.make(alike, [fixnum(1), fixnum(2)].into_iter()).unwrap());
        assert!(Shape::Point.of(mc, forged).is_none());
        // A subtype has the declared fields first.
        let above = Value::object(mc, Shape::Point.kind(mc).unwrap());
        let below = structs.make_type(name, above, symbols(mc, &["z"]), plain(mc, 1), fixnum(0), Value::FALSE).unwrap();
        let deeper = structs.make_type(name, Value::object(mc, below), symbols(mc, &[]), plain(mc, 0), fixnum(0), Value::FALSE).unwrap();
        assert_eq!((below.builtin(mc), deeper.builtin(mc), deeper.fields(mc)), (ids[0], ids[0], 3));
        let extended = Value::object(mc, structs.make(deeper, [fixnum(1), fixnum(2), fixnum(3)].into_iter()).unwrap());
        assert!(Shape::Point.of(mc, extended).is_some() && Shape::Key.of(mc, extended).is_none());
        // A subtype is not the arena's type of the struct.
        assert!(Shape::Point.kind(mc).unwrap() != below);
        let sealed = Value::object(mc, Shape::Key.kind(mc).unwrap());
        assert_eq!(structs.make_type(name, sealed, symbols(mc, &[]), plain(mc, 0), fixnum(0), Value::FALSE).err(), Some(Fault::WrongType));
    });
}
