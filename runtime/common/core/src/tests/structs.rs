use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::{Symbol, Symbols};
use ragwort_common_types::vector::Vector;

use super::{BuiltinField, BuiltinStruct, FieldFlags, Structs, TypeFlags};
use crate::kind::Kind;
use crate::{Fault, Group, Groups, HostContext};
use crate::objects::{StructFields, StructTypeFields};

/// A struct of [`Shapes`] that a program makes instances of.
#[derive(crate::BuiltinStruct)]
#[builtin(name = "point")]
struct Point<'gc> {
    x: Value<'gc>,
    #[mutable]
    y: Value<'gc>,
}

/// A struct of [`Shapes`] that only its group makes.
#[derive(crate::BuiltinStruct)]
#[builtin(name = "key", constructor = Shapes::MakeKey)]
struct Key<'gc> {
    #[private]
    secret: Value<'gc>,
}

/// A struct with the name and the fields of [`Point`], in another group.
#[derive(crate::BuiltinStruct)]
#[builtin(name = "point")]
struct OtherPoint<'gc> {
    x: Value<'gc>,
    #[mutable]
    y: Value<'gc>,
}

/// A struct with a field that only the host writes.
#[derive(crate::BuiltinStruct)]
#[builtin(name = "written")]
struct Written<'gc> {
    #[host_written]
    x: Value<'gc>,
}

/// A struct whose fields have names that are not Rust names.
#[derive(crate::BuiltinStruct)]
#[builtin(name = "door", identity)]
struct Door<'gc> {
    #[field(name = "open?")]
    #[mutable]
    is_open: Value<'gc>,
    #[private]
    #[mutable]
    last_key: Value<'gc>,
}

/// A struct without fields.
#[derive(crate::BuiltinStruct)]
#[builtin(name = "token", sealed)]
struct Token;

/// The groups of the structs.
mod groups {
    // The tests call no operation of these groups.
    #![allow(dead_code)]

    use super::*;

    /// The group of [`Point`] and [`Key`].
    #[derive(crate::Group)]
    #[group(name = "shapes", number = 300, calls = refuse, structs(Point, Key))]
    pub(super) enum Shapes {
        #[op("nothing", 0)] Nothing,
        #[op("make-key", 1, DISCARD, builds = Key)] MakeKey,
    }

    /// The group of the other structs.
    #[derive(crate::Group)]
    #[group(name = "others", number = 301, calls = refuse_other, structs(OtherPoint, Written, Door, Token))]
    pub(super) enum Others {
        #[op("nothing", 0)] Nothing,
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
        let point = Point::kind(mc).unwrap();
        assert!(point == Point::kind(mc).unwrap());
        assert_eq!(Vector::of(mc.builtin_structs()).unwrap().items(mc).len(), 2);
        let key = Key::kind(mc).unwrap();
        assert!(key != point && point == Point::kind(mc).unwrap() && key == Key::kind(mc).unwrap());
        assert_eq!(Vector::of(mc.builtin_structs()).unwrap().items(mc).len(), 4);
        let structs = Structs(mc);
        assert!(Symbol::of(point.name(mc)).is_some() && point.name(mc) == Pairs::new(mc).elements(symbols(mc, &["point"])).next().unwrap());
        assert_eq!((point.fields(mc), point.builtin(mc), key.builtin(mc)), (2, Point::DECLARED.id(), Key::DECLARED.id()));
        assert_eq!((structs.field_flags(point, 0), structs.field_flags(point, 1)), (FieldFlags::empty(), FieldFlags::MUTABLE));
        // A struct without a constructor is sealed.
        assert_eq!((structs.type_flags(point), structs.type_flags(key)), (TypeFlags::empty(), TypeFlags::OMIT_CONSTRUCTOR | TypeFlags::SEALED));
        assert_eq!(structs.field_named(point, Pairs::new(mc).elements(symbols(mc, &["y"])).next().unwrap(), Value::FALSE), Some(1));
        // No dot site of a program sees a private field.
        assert_eq!(structs.field_named(key, Pairs::new(mc).elements(symbols(mc, &["secret"])).next().unwrap(), Value::FALSE), None);
        mc.set_root(0, Point { x: fixnum(1), y: fixnum(2) }.make(mc).unwrap().value(mc));
    });
    arena.set_evacuate_all(true);
    arena.collect();
    arena.collect();
    arena.mutate(|mc| {
        let made = Point::of(mc, mc.root(0)).unwrap();
        assert!(made.instance().kind(mc).unwrap() == Point::kind(mc).unwrap());
        assert_eq!((made.x(mc), made.y(mc)), (fixnum(1), fixnum(2)));
        assert_eq!(Vector::of(mc.builtin_structs()).unwrap().items(mc).len(), 4);
    });
    let other = Arena::new(1 << 20, 0);
    other.mutate(|mc| {
        assert!(Vector::of(mc.builtin_structs()).is_none());
        assert_eq!(Key::kind(mc).unwrap().builtin(mc), Key::DECLARED.id());
        assert_eq!(Vector::of(mc.builtin_structs()).unwrap().items(mc).len(), 2);
    });
}

/// An instance is recognised by the id of its type. A type that a program could make has none, whatever its name and fields.
/// A subtype keeps the id.
#[test]
fn a_builtin_struct_is_recognised_by_its_id() {
    let ids = [Point::DECLARED.id(), Key::DECLARED.id(), OtherPoint::DECLARED.id()];
    assert!(ids[0] != ids[1] && ids[0] != ids[2] && ids[1] != ids[2]);
    assert_eq!(ids, [301 << 16, (301 << 16) | 1, 302 << 16]);
    assert_eq!((Key::DECLARED.group(), OtherPoint::DECLARED.group(), Shapes::NUMBER), (300, 301, 300));
    // A group's table lists its structs.
    let listed: Vec<_> = Groups::of::<(Shapes, (Others, ()))>().iter().map(|table| table.structs.len()).collect();
    assert_eq!(listed, [2, 4]);
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let structs = Structs(mc);
        let point = Point { x: fixnum(1), y: fixnum(2) }.make(mc).unwrap().value(mc);
        assert!(Point::of(mc, point).is_some());
        assert!(Key::of(mc, point).is_none() && OtherPoint::of(mc, point).is_none());
        assert!(Point::of(mc, fixnum(1)).is_none() && Point::of(mc, Value::object(mc, Point::kind(mc).unwrap())).is_none());
        // The same name and fields, made as the type of a `struct` form is.
        let name = Pairs::new(mc).elements(symbols(mc, &["point"])).next().unwrap();
        let alike = structs.make_type(name, Value::FALSE, symbols(mc, &["x", "y"]), plain(mc, 2), fixnum(0), Value::FALSE).unwrap();
        assert_eq!(alike.builtin(mc), 0);
        let forged = Value::object(mc, structs.make(alike, [fixnum(1), fixnum(2)].into_iter()).unwrap());
        assert!(Point::of(mc, forged).is_none());
        // A subtype has the declared fields first.
        let above = Value::object(mc, Point::kind(mc).unwrap());
        let below = structs.make_type(name, above, symbols(mc, &["z"]), plain(mc, 1), fixnum(0), Value::FALSE).unwrap();
        let deeper = structs.make_type(name, Value::object(mc, below), symbols(mc, &[]), plain(mc, 0), fixnum(0), Value::FALSE).unwrap();
        assert_eq!((below.builtin(mc), deeper.builtin(mc), deeper.fields(mc)), (ids[0], ids[0], 3));
        let extended = Value::object(mc, structs.make(deeper, [fixnum(1), fixnum(2), fixnum(3)].into_iter()).unwrap());
        assert!(Point::of(mc, extended).is_some() && Key::of(mc, extended).is_none());
        // The view reads the declared fields of an instance of a subtype.
        assert_eq!(Point::of(mc, extended).unwrap().y(mc), fixnum(2));
        // Only an instance of the struct itself is exact. A subtype keeps the id, but it is not.
        assert!(structs.is_exactly_builtin(point, Point::DECLARED));
        assert!(!structs.is_exactly_builtin(extended, Point::DECLARED) && !structs.is_exactly_builtin(forged, Point::DECLARED));
        assert!(!structs.is_exactly_builtin(point, Key::DECLARED) && !structs.is_exactly_builtin(fixnum(1), Point::DECLARED));
        // A subtype is not the arena's type of the struct.
        assert!(Point::kind(mc).unwrap() != below);
        let sealed = Value::object(mc, Key::kind(mc).unwrap());
        assert_eq!(structs.make_type(name, sealed, symbols(mc, &[]), plain(mc, 0), fixnum(0), Value::FALSE).err(), Some(Fault::WrongType));
    });
}

/// `builds` in a group tells the compiler which struct an operation returns.
#[test]
fn a_group_declares_the_struct_that_an_operation_builds() {
    let maker = Shapes::MakeKey.def();
    assert_eq!(maker.makes, Some(Kind::Struct));
    assert!(maker.builds.is_some_and(|built| built.id() == Key::DECLARED.id()));
    assert!(Shapes::Nothing.def().builds.is_none());
    // A struct names the operation that a program makes its instances with.
    assert_eq!((Key::DECLARED.constructor(), Point::DECLARED.constructor()), (Some(Shapes::MakeKey.op()), None));
    assert_eq!((Point::DECLARED.position("x"), Point::DECLARED.position("y")), (0, 1));
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let point = Point { x: fixnum(1), y: fixnum(2) }.make(mc).unwrap();
        let key = Key { secret: fixnum(1) }.make(mc).unwrap();
        // The view of an instance, for the code of an operation.
        point.set_y(mc, fixnum(7));
        assert_eq!((point.x(mc), point.y(mc)), (fixnum(1), fixnum(7)));
        let read = Point::of(mc, point.value(mc)).unwrap().get(mc);
        assert_eq!((read.x, read.y), (fixnum(1), fixnum(7)));
        assert!(Point::of(mc, key.value(mc)).is_none());
        assert_eq!(Key::of(mc, key.value(mc)).unwrap().secret(mc), fixnum(1));
    });
}

/// The derive declares the fields by their names, and the flags that the attributes say.
#[test]
fn a_derived_struct_declares_its_fields_and_flags() {
    let door = Door::DECLARED;
    assert_eq!((door.name, door.fields[0].name, door.fields[1].name), ("door", "open?", "last-key"));
    assert_eq!((door.fields[0].flags, door.fields[1].flags), (FieldFlags::MUTABLE, FieldFlags::MUTABLE | FieldFlags::PRIVATE));
    // A private field takes the constructor away.
    assert_eq!(door.flags, TypeFlags::IDENTITY | TypeFlags::OMIT_CONSTRUCTOR);
    assert_eq!(Written::DECLARED.fields[0].flags, FieldFlags::MUTABLE | FieldFlags::HOST_WRITTEN);
    assert_eq!((Point::DECLARED.flags, Token::DECLARED.flags, Token::DECLARED.fields.len()), (TypeFlags::empty(), TypeFlags::SEALED, 0));
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let made = Door { is_open: Value::FALSE, last_key: fixnum(1) }.make(mc).unwrap();
        made.set_is_open(mc, Value::TRUE);
        made.set_last_key(mc, fixnum(2));
        assert_eq!((made.is_open(mc), made.last_key(mc)), (Value::TRUE, fixnum(2)));
        let token = Token.make(mc).unwrap();
        assert!(Token::of(mc, token.value(mc)).is_some() && Token::of(mc, made.value(mc)).is_none());
    });
}

/// No arena makes a struct that has a field with a predicate. The derive declares no such struct.
const CHECKED: BuiltinStruct = BuiltinStruct::new(301, 100, "checked", &[BuiltinField { name: "x", flags: FieldFlags::CHECKED }], TypeFlags::empty());

/// No arena makes a struct with a field that only the host writes but that is not mutable. The derive declares no such struct.
const CONSTANT: BuiltinStruct =
    BuiltinStruct::new(301, 101, "constant", &[BuiltinField { name: "x", flags: FieldFlags::HOST_WRITTEN }], TypeFlags::OMIT_CONSTRUCTOR);

/// Only the host writes a [`FieldFlags::HOST_WRITTEN`] field. A program reads it as a mutable field.
#[test]
fn a_program_cannot_assign_a_host_written_field() {
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        assert_eq!(Structs(mc).builtin(&CHECKED).err(), Some(Fault::Malformed));
        assert_eq!(Structs(mc).builtin(&CONSTANT).err(), Some(Fault::Malformed));
        // A program that makes instances would store a private field, and a field that only the host writes. The derive
        // declares no such struct.
        for (number, kept) in [Key::DECLARED, Written::DECLARED].into_iter().enumerate() {
            let open = BuiltinStruct { name: kept.name, fields: kept.fields, flags: TypeFlags::empty(), id: kept.id + 100 + number as u64, constructor: None };
            assert_eq!(Structs(mc).builtin(&open).err(), Some(Fault::Malformed));
        }
        let written = Written::kind(mc).unwrap();
        let structs = Structs(mc);
        assert!(structs.is_mutable(written, 0) && !structs.is_assignable(written, 0));
        assert_eq!(structs.dot_assignable(written, 0), Err(Fault::Immutable));
        let point = Point::kind(mc).unwrap();
        assert!(structs.is_assignable(point, 1) && !structs.is_assignable(point, 0));
        assert_eq!((structs.dot_assignable(point, 1), structs.dot_assignable(point, 0)), (Ok(()), Err(Fault::Immutable)));
    });
}
