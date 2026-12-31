use crate::external::{ExternalRef, ExternalRefs};
use crate::gc::Arena;
use crate::num::Ints;
use crate::pair::Pairs;
use crate::string::{concat, from_str};
use crate::symbol::Symbol;

use super::*;

/// Returns an arena. Root 0 holds the symbol table. Root 1 holds the values that a test keeps across collections.
fn arena() -> Arena {
    let arena = Arena::new(64 << 20, 2);
    arena.mutate(|mc| mc.set_root(0, Symbols::with_seed(mc, 1).unwrap().value(mc)));
    arena
}

fn fix<'gc>(number: i64) -> Value<'gc> {
    Value::fixnum(number).unwrap()
}

fn text<'gc>(mc: &Mutation<'gc>, string: &str) -> Value<'gc> {
    from_str(&Strings::new(mc), string).unwrap().value()
}

fn symbol<'gc>(mc: &Mutation<'gc>, name: &str) -> Value<'gc> {
    Symbols::of(mc.root(0)).unwrap().intern_str(&Strings::new(mc), name).unwrap().value(mc)
}

/// The lookups of a table with each place reduced to its position, for the tests that are not about shapes.
trait Positions<'gc> {
    fn found(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<(usize, Value<'gc>)>, Error>;
    fn set_found(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<usize, TableError>;
    fn field_set(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<usize, TableError>;
}

impl<'gc> Positions<'gc> for Table<'gc> {
    fn found(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<(usize, Value<'gc>)>, Error> {
        Ok(self.find(mc, key)?.map(|(place, value)| (place.position, value)))
    }

    fn set_found(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<usize, TableError> {
        Ok(self.set_finding(mc, key, value)?.position)
    }

    fn field_set(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<usize, TableError> {
        Ok(self.set_field(mc, key, value)?.position)
    }
}

fn entries<'gc>(mc: &Mutation<'gc>, table: Table<'gc>) -> Vec<(Value<'gc>, Value<'gc>)> {
    table.entries(mc).collect()
}

/// Adds `key` with a value no other key of the table has, and returns that value.
fn add<'gc>(mc: &Mutation<'gc>, table: Table<'gc>, key: Value<'gc>) -> Value<'gc> {
    let value = fix(table.len(mc) as i64 + 1);
    table.set(mc, key, value).unwrap();
    value
}

#[test]
fn a_table_holds_what_is_set_until_it_is_removed() {
    arena().mutate(|mc| {
        let table = Tables::new(mc).make().unwrap();
        assert!(table.is_empty(mc));
        assert_eq!(table.get(mc, fix(1)), Ok(None));
        assert_eq!(table.delete(mc, fix(1)), Ok(false));
        table.set(mc, fix(1), Value::TRUE).unwrap();
        table.set(mc, fix(2), Value::FALSE).unwrap();
        assert_eq!((table.len(mc), table.get(mc, fix(1)), table.get(mc, fix(2))), (2, Ok(Some(Value::TRUE)), Ok(Some(Value::FALSE))));
        // Setting a key again changes its value and nothing else.
        table.set(mc, fix(1), Value::NULL).unwrap();
        assert_eq!((table.len(mc), table.get(mc, fix(1))), (2, Ok(Some(Value::NULL))));
        assert_eq!(table.delete(mc, fix(1)), Ok(true));
        assert_eq!(table.delete(mc, fix(1)), Ok(false));
        assert_eq!((table.len(mc), table.get(mc, fix(1)), table.get(mc, fix(2))), (1, Ok(None), Ok(Some(Value::FALSE))));
        table.clear(mc).unwrap();
        assert_eq!((table.len(mc), table.get(mc, fix(2)), entries(mc, table)), (0, Ok(None), vec![]));
        table.set(mc, fix(3), fix(4)).unwrap();
        assert_eq!(entries(mc, table), [(fix(3), fix(4))]);
        assert!(Table::of(fix(1)).is_none() && Table::of(table.value(mc)) == Some(table));
    });
}

/// A frozen table rejects every change and still reads as before. The mark is in the table's count of entries, so the count is checked too.
#[test]
fn a_frozen_table_rejects_every_change() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        // A table with a shape, a table with keys of its own, and a table that left its shape for a key that is no field name.
        let fields = tables.make().unwrap();
        fields.set(mc, symbol(mc, "x"), fix(1)).unwrap();
        fields.set(mc, symbol(mc, "y"), fix(2)).unwrap();
        let map = tables.make().unwrap();
        map.set(mc, fix(10), fix(1)).unwrap();
        map.set(mc, text(mc, "a longer key than a short string holds"), fix(2)).unwrap();
        let mixed = tables.make().unwrap();
        mixed.set(mc, symbol(mc, "x"), fix(1)).unwrap();
        mixed.set(mc, fix(10), fix(2)).unwrap();
        for table in [fields, map, mixed] {
            let (key, value) = entries(mc, table)[0];
            assert!(!table.is_frozen(mc));
            // A write remembers where the key is while the table can still change.
            let (place, _) = table.find(mc, key).unwrap().unwrap();
            let shape = place.shape.map_or(Value::FALSE, |shape| shape.value(mc));
            assert!(table.set_hinted(mc, key, place.position, shape, value));
            table.freeze(mc).unwrap();
            assert!(table.is_frozen(mc));
            assert_eq!((table.len(mc), table.get(mc, key)), (2, Ok(Some(value))));
            assert_eq!(table.set(mc, key, fix(9)), Err(TableError::Immutable));
            assert_eq!(table.set(mc, symbol(mc, "new"), fix(9)), Err(TableError::Immutable));
            assert_eq!(table.set_field(mc, key, fix(9)).map(drop), Err(TableError::Immutable));
            assert_eq!(table.delete(mc, key), Err(TableError::Immutable));
            assert_eq!(table.clear(mc), Err(TableError::Immutable));
            // The remembered write fails now, and leaves the value.
            assert!(!table.set_at(mc, key, place.position, fix(9)));
            assert!(!table.set_hinted(mc, key, place.position, shape, fix(9)));
            // A read of the frozen table gives a place too. A read through it works, and a write through it is refused like any other:
            // the place names the shape of the keys, never the shape that the frozen table has inside.
            let (read, found) = table.find(mc, key).unwrap().unwrap();
            let read_shape = read.shape.map_or(Value::FALSE, |shape| shape.value(mc));
            assert_eq!((found, read_shape, read.position), (value, shape, place.position));
            assert_eq!(table.get_hinted(mc, key, read.position, read_shape), Some(value));
            assert!(!table.set_hinted(mc, key, read.position, read_shape, fix(9)));
            assert!(!table.set_at(mc, key, read.position, fix(9)));
            assert_eq!(table.shape(mc).map(|shape| shape.value(mc)), place.shape.map(|shape| shape.value(mc)));
            assert_eq!((table.len(mc), table.get(mc, key), entries(mc, table).len()), (2, Ok(Some(value)), 2));
            // A copy is a table of its own, and is not frozen.
            let copy = table.copy(mc).unwrap();
            assert!(!copy.is_frozen(mc));
            copy.set(mc, key, fix(9)).unwrap();
            assert_eq!((copy.get(mc, key), table.get(mc, key)), (Ok(Some(fix(9))), Ok(Some(value))));
        }
    });
}

#[test]
fn entries_stay_in_the_order_they_were_added() {
    arena().mutate(|mc| {
        let table = Tables::new(mc).make().unwrap();
        // Add enough entries to rebuild the arrays several times, in an order that no hash order would produce.
        let keys: Vec<i64> = (0..5000).map(|i| (i * 7919) % 5000).collect();
        for &key in &keys {
            table.set(mc, fix(key), fix(key * 2)).unwrap();
        }
        assert_eq!(entries(mc, table), keys.iter().map(|&key| (fix(key), fix(key * 2))).collect::<Vec<_>>());
        // Setting an existing key keeps its position. A key that was removed and is set again becomes the last entry.
        table.set(mc, fix(keys[10]), Value::TRUE).unwrap();
        assert_eq!(entries(mc, table)[10], (fix(keys[10]), Value::TRUE));
        assert_eq!(table.delete(mc, fix(keys[3])), Ok(true));
        table.set(mc, fix(keys[3]), Value::FALSE).unwrap();
        let after = entries(mc, table);
        assert_eq!((after.len(), after[3].0, after[4999]), (5000, fix(keys[4]), (fix(keys[3]), Value::FALSE)));
        // Removing most entries and adding others keeps the remaining entries in order, through the rebuilds that drop the tombstones.
        for &key in keys.iter().filter(|&&key| key % 10 != 0) {
            assert_eq!(table.delete(mc, fix(key)), Ok(true));
        }
        for extra in 5000..9000 {
            table.set(mc, fix(extra), Value::NULL).unwrap();
        }
        let kept = keys.iter().filter(|&&key| key % 10 == 0 && key != keys[3]).map(|&key| fix(key));
        let last = if keys[3] % 10 == 0 {
            Some(fix(keys[3]))
        } else {
            None
        };
        let expected: Vec<_> = kept.chain(last).chain((5000..9000).map(fix)).collect();
        assert_eq!(table.entries(mc).map(|(key, _)| key).collect::<Vec<_>>(), expected);
        assert_eq!(table.len(mc), expected.len());
        for &key in &keys {
            assert_eq!(table.get(mc, fix(key)).unwrap().is_some(), key % 10 == 0, "{key}");
        }
    });
}

#[test]
fn a_table_made_with_room_takes_that_many_entries_as_it_is() {
    let arena = arena();
    arena.mutate(|mc| mc.set_root(1, Tables::new(mc).with_room(100).unwrap().value(mc)));
    let before = arena.used();
    arena.mutate(|mc| {
        let table = Table::of(mc.root(1)).unwrap();
        for key in 0..100 {
            table.set(mc, fix(key), fix(key)).unwrap();
        }
        assert_eq!((table.len(mc), table.get(mc, fix(99))), (100, Ok(Some(fix(99)))));
    });
    assert_eq!(arena.used(), before);
}

#[test]
fn keys_are_the_same_by_value_or_by_identity_as_their_kind_has_it() {
    arena().mutate(|mc| {
        let (strings, nums, pairs) = (Strings::new(mc), Nums::new(mc), Pairs::new(mc));
        let table = Tables::new(mc).make().unwrap();
        // Strings are compared by their characters, however they are stored: inline in the value word, in the arena, or outside it.
        let long = "a string of more characters than a value holds, with é and 日本 in it";
        let (short, flat) = (add(mc, table, text(mc, "id")), add(mc, table, text(mc, long)));
        let joined = concat(&strings, strings.string(text(mc, &long[..20])).unwrap(), strings.string(text(mc, &long[20..])).unwrap()).unwrap();
        assert_eq!(table.get(mc, text(mc, "id")), Ok(Some(short)));
        assert_eq!(table.get(mc, text(mc, long)), Ok(Some(flat)));
        assert_eq!(table.get(mc, joined.value()), Ok(Some(flat)));
        assert_eq!(table.get(mc, text(mc, &long[1..])), Ok(None));
        // A symbol and the string of its name are different keys.
        let named = add(mc, table, symbol(mc, "id"));
        assert_eq!((table.get(mc, symbol(mc, "id")), table.get(mc, text(mc, "id"))), (Ok(Some(named)), Ok(Some(short))));
        assert_eq!(table.get(mc, symbol(mc, "other")), Ok(None));
        // Numbers are compared by value and exactness.
        fn big<'gc>(nums: &Nums<'_, 'gc>, negative: bool) -> Value<'gc> {
            let large = if negative {
                -(1 << 100)
            } else {
                1 << 100
            };
            Ints(nums).from_i128(large).unwrap().value()
        }
        let (one, one_inexact, huge) = (add(mc, table, fix(1)), add(mc, table, Value::flonum(mc, 1.0).unwrap()), add(mc, table, big(&nums, false)));
        assert_eq!(table.get(mc, fix(1)), Ok(Some(one)));
        assert_eq!(table.get(mc, Value::flonum(mc, 1.0).unwrap()), Ok(Some(one_inexact)));
        assert_eq!(table.get(mc, big(&nums, false)), Ok(Some(huge)));
        assert_eq!(table.get(mc, big(&nums, true)), Ok(None));
        // A flonum that does not fit in the value word is an object. It is still compared by its value.
        let boxed = 1e300;
        assert!(Value::inline_flonum(boxed).is_none());
        let small = add(mc, table, Value::flonum(mc, boxed).unwrap());
        assert_eq!(table.get(mc, Value::flonum(mc, boxed).unwrap()), Ok(Some(small)));
        // Characters and constants are compared by their value words.
        let (letter, truth, empty) = (add(mc, table, Value::char('x')), add(mc, table, Value::TRUE), add(mc, table, Value::NULL));
        assert_eq!((table.get(mc, Value::char('x')), table.get(mc, Value::TRUE), table.get(mc, Value::NULL)), (Ok(Some(letter)), Ok(Some(truth)), Ok(Some(empty))));
        assert_eq!((table.get(mc, Value::char('y')), table.get(mc, Value::FALSE)), (Ok(None), Ok(None)));
        // Any other object is compared by identity: two lists with the same items are two keys.
        let (first, second) = (pairs.list(&[fix(1), fix(2)]).unwrap(), pairs.list(&[fix(1), fix(2)]).unwrap());
        let (one_list, other_list) = (add(mc, table, first), add(mc, table, second));
        assert_eq!((table.get(mc, first), table.get(mc, second)), (Ok(Some(one_list)), Ok(Some(other_list))));
        assert_eq!(table.get(mc, pairs.list(&[fix(1), fix(2)]).unwrap()), Ok(None));
        assert_eq!(table.len(mc), 12);
    });
}

/// An object that is compared by identity is hashed by its object word. A collection that moves objects changes those hashes, and the table must still find every key.
#[test]
fn keys_by_identity_are_found_after_objects_move() {
    let mut arena = arena();
    arena.mutate(|mc| {
        let (tables, pairs) = (Tables::new(mc), Pairs::new(mc));
        let (table, plain) = (tables.make().unwrap(), tables.make().unwrap());
        let mut keys = Value::NULL;
        for number in 0..2000 {
            let key = pairs.cons(fix(number), Value::NULL).unwrap().value(mc);
            table.set(mc, key, fix(number)).unwrap();
            table.set(mc, fix(number), key).unwrap();
            plain.set(mc, text(mc, &format!("a longer key, number {number}")), fix(number)).unwrap();
            keys = pairs.cons(key, keys).unwrap().value(mc);
            // Allocate garbage between the keys, so that a collection has holes to move the keys into.
            pairs.list(&[fix(number); 20]).unwrap();
        }
        assert!(!table.is_stale(mc) && !plain.is_stale(mc));
        mc.set_root(1, pairs.list(&[table.value(mc), plain.value(mc), keys]).unwrap());
    });
    for round in 0..3 {
        arena.set_evacuate_all(true);
        arena.collect();
        arena.mutate(|mc| {
            let pairs = Pairs::new(mc);
            let kept: Vec<_> = pairs.elements(mc.root(1)).collect();
            let (table, plain) = (Table::of(kept[0]).unwrap(), Table::of(kept[1]).unwrap());
            // Only the table with keys hashed by object word has to rebuild its index.
            assert!(table.is_stale(mc) && !plain.is_stale(mc), "round {round}");
            let mut number = 2000;
            for key in pairs.elements(kept[2]) {
                number -= 1;
                assert_eq!(table.get(mc, key), Ok(Some(fix(number))));
                assert_eq!(table.get(mc, fix(number)), Ok(Some(key)));
                assert_eq!(plain.get(mc, text(mc, &format!("a longer key, number {number}"))), Ok(Some(fix(number))));
            }
            assert!(!table.is_stale(mc));
            assert_eq!((table.len(mc), plain.len(mc)), (4000, 2000));
            // The table still works after the rebuild: a removed key is gone, and a key that is set again is found.
            let first = pairs.elements(kept[2]).next().unwrap();
            assert_eq!(table.delete(mc, first), Ok(true));
            assert_eq!(table.get(mc, first), Ok(None));
            table.set(mc, first, fix(1999)).unwrap();
            assert_eq!(table.get(mc, first), Ok(Some(fix(1999))));
        });
    }
}

/// Kinds of external references.
const USER_ID: u32 = 1;
const CHANNEL_ID: u32 = 2;

/// An external reference is compared as a key by its kind and number, and a box by its identity.
#[test]
fn external_references_are_keys_by_kind_and_number() {
    let mut arena = arena();
    arena.mutate(|mc| {
        let (by_value, by_identity) = (Tables::new(mc).make().unwrap(), Tables::new(mc).make().unwrap());
        for id in 0..500 {
            by_value.set(mc, user(mc, USER_ID, id), fix(id as i64)).unwrap();
        }
        // Another reference to an equal value is the same key. A reference of another kind is a different key, although it has the same number. The number 7 is a different key too.
        assert_eq!(by_value.len(mc), 500);
        by_value.set(mc, user(mc, USER_ID, 7), Value::TRUE).unwrap();
        assert_eq!((by_value.len(mc), by_value.get(mc, user(mc, USER_ID, 7)), by_value.get(mc, user(mc, USER_ID, 8)), by_value.get(mc, user(mc, USER_ID, 500))), (500, Ok(Some(Value::TRUE)), Ok(Some(fix(8))), Ok(None)));
        let other = user(mc, CHANNEL_ID, 7);
        assert_eq!((by_value.get(mc, other), by_value.get(mc, fix(7))), (Ok(None), Ok(None)));
        by_value.set(mc, other, Value::FALSE).unwrap();
        assert_eq!((by_value.get(mc, other), by_value.get(mc, user(mc, USER_ID, 7)), by_value.len(mc)), (Ok(Some(Value::FALSE)), Ok(Some(Value::TRUE)), 501));
        assert_eq!(by_value.delete(mc, user(mc, USER_ID, 7)), Ok(true));
        assert_eq!((by_value.get(mc, user(mc, USER_ID, 7)), by_value.get(mc, other)), (Ok(None), Ok(Some(Value::FALSE))));
        // Each pair is its own key.
        let pairs = Pairs::new(mc);
        let handles: Vec<_> = (0..500).map(|number| pairs.cons(fix(number % 2), Value::NULL).unwrap().value(mc)).collect();
        for (number, &handle) in handles.iter().enumerate() {
            by_identity.set(mc, handle, fix(number as i64)).unwrap();
        }
        assert_eq!((by_identity.len(mc), by_identity.get(mc, handles[3]), by_identity.get(mc, pairs.cons(fix(1), Value::NULL).unwrap().value(mc))), (500, Ok(Some(fix(3))), Ok(None)));
        mc.set_root(1, pairs.list(&[by_value.value(mc), by_identity.value(mc), pairs.list(&handles).unwrap()]).unwrap());
    });
    arena.set_evacuate_all(true);
    arena.collect();
    arena.mutate(|mc| {
        let pairs = Pairs::new(mc);
        let kept: Vec<_> = pairs.elements(mc.root(1)).collect();
        let (by_value, by_identity) = (Table::of(kept[0]).unwrap(), Table::of(kept[1]).unwrap());
        // The hash of an external reference does not depend on its object word. A key compared by identity does.
        assert!(!by_value.is_stale(mc) && by_identity.is_stale(mc));
        assert_eq!(by_value.get(mc, user(mc, USER_ID, 8)), Ok(Some(fix(8))));
        for (number, handle) in pairs.elements(kept[2]).enumerate() {
            assert_eq!(by_identity.get(mc, handle), Ok(Some(fix(number as i64))));
        }
    });
}

fn user<'gc>(mc: &Mutation<'gc>, kind: u32, id: u32) -> Value<'gc> {
    ExternalRefs::new(mc).make(kind, id).unwrap().value(mc)
}

/// References of two kinds are never equal, in either order, and are two keys.
#[test]
fn references_of_two_kinds_are_not_equal() {
    arena().mutate(|mc| {
        let (ann, channel) = (user(mc, USER_ID, 7), user(mc, CHANNEL_ID, 7));
        let (ann, channel) = (ExternalRef::of(ann).unwrap(), ExternalRef::of(channel).unwrap());
        assert_eq!((ann.same(mc, channel), channel.same(mc, ann)), (false, false));
        assert!(ann.same(mc, ExternalRef::of(user(mc, USER_ID, 7)).unwrap()));
        let table = Tables::new(mc).make().unwrap();
        table.set(mc, ann.value(mc), fix(1)).unwrap();
        table.set(mc, channel.value(mc), fix(2)).unwrap();
        assert_eq!((table.len(mc), table.get(mc, user(mc, USER_ID, 7)), table.get(mc, user(mc, CHANNEL_ID, 7))), (2, Ok(Some(fix(1))), Ok(Some(fix(2)))));
    });
}

/// A position is the place where an entry was found. It finds that entry again without hashing, for as long as the entry stays at that position.
#[test]
fn an_entry_is_read_and_set_at_the_position_it_was_found() {
    arena().mutate(|mc| {
        let table = Tables::new(mc).make().unwrap();
        let (name, id, count) = (symbol(mc, "name"), symbol(mc, "id"), fix(3));
        assert_eq!((table.set_found(mc, name, fix(1)), table.set_found(mc, id, fix(2)), table.set_found(mc, count, fix(3))), (Ok(0), Ok(1), Ok(2)));
        assert_eq!((table.found(mc, id), table.found(mc, symbol(mc, "other"))), (Ok(Some((1, fix(2)))), Ok(None)));
        assert_eq!((table.get_at(mc, id, 1), table.get_at(mc, count, 2)), (Some(fix(2)), Some(fix(3))));
        // The position of another key finds nothing, and neither does a position past the entries.
        assert_eq!((table.get_at(mc, id, 0), table.get_at(mc, id, 3), table.get_at(mc, id, usize::MAX / 4)), (None, None, None));
        assert_eq!((table.set_at(mc, id, 1, fix(20)), table.set_at(mc, id, 0, fix(30)), table.set_at(mc, id, 9, fix(40))), (true, false, false));
        assert_eq!((table.get(mc, id), table.get(mc, name)), (Ok(Some(fix(20))), Ok(Some(fix(1)))));
        // Setting an existing key keeps its position.
        assert_eq!(table.set_found(mc, id, fix(21)), Ok(1));
        // A removed entry is not found at its old position. The key gets a new position when it is set again.
        assert_eq!(table.delete(mc, id), Ok(true));
        assert_eq!((table.get_at(mc, id, 1), table.set_at(mc, id, 1, fix(5))), (None, false));
        assert_eq!((table.set_found(mc, id, fix(22)), table.get_at(mc, id, 3), table.get_at(mc, count, 2)), (Ok(3), Some(fix(22)), Some(fix(3))));
        // A rebuild compacts the entries. The old positions then find nothing, or hold another key.
        for extra in 100..200 {
            table.set(mc, fix(extra), Value::NULL).unwrap();
        }
        assert_eq!((table.found(mc, name), table.found(mc, count), table.found(mc, id)), (Ok(Some((0, fix(1)))), Ok(Some((1, fix(3)))), Ok(Some((2, fix(22))))));
        assert_eq!((table.get_at(mc, id, 3), table.get_at(mc, count, 2)), (None, None));
    });
}

const LONG_KEY: &str = "a string key that is too long to fit in a word";

/// Returns one key of each kind that is compared by value.
fn value_keys<'gc>(mc: &Mutation<'gc>) -> Vec<Value<'gc>> {
    vec![symbol(mc, "id"), text(mc, LONG_KEY), fix(7), Value::char('x'), Value::TRUE, Value::flonum(mc, 1.5).unwrap()]
}

/// Returns a shape with the symbols `names` as its keys.
fn shape_of<'gc>(mc: &Mutation<'gc>, names: &[&str]) -> Shape<'gc> {
    let keys: Vec<Value<'gc>> = names.iter().map(|name| symbol(mc, name)).collect();
    Tables::new(mc).shape(&keys).unwrap()
}

/// Returns a table of `shape` whose values are the numbers `values`, with `None` for a key that is left out.
fn shaped<'gc>(mc: &Mutation<'gc>, shape: Shape<'gc>, values: &[Option<i64>]) -> Table<'gc> {
    Tables::new(mc).shaped(shape, values.iter().map(|value| value.map(fix))).unwrap()
}

/// Returns the entries of `table` as names and numbers. The keys are symbols and the values are fixnums.
fn named<'gc>(mc: &Mutation<'gc>, table: Table<'gc>) -> Vec<(String, i64)> {
    let strings = Strings::new(mc);
    entries(mc, table).into_iter().map(|(key, value)| (crate::string::display(&strings, Symbol::of(key).unwrap().name(mc)).to_string(), value.as_fixnum().unwrap())).collect()
}

fn pairs_of(entries: &[(&str, i64)]) -> Vec<(String, i64)> {
    entries.iter().map(|&(name, number)| (name.to_string(), number)).collect()
}

/// A table made from a shape has the entries that setting each key in order gives, and every key is at its position in the shape.
#[test]
fn a_table_made_from_a_shape_has_the_entries_its_keys_and_values_make() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let keys = value_keys(mc);
        let shape = tables.shape(&keys).unwrap();
        assert_eq!((shape.len(mc), shape.is_empty(mc), shape.key(mc, 1), shape.key(mc, 6)), (6, false, Some(keys[1]), None));
        let values: Vec<Value> = (10..16).map(fix).collect();
        let made = tables.shaped(shape, values.iter().map(|&value| Some(value))).unwrap();
        let plain = tables.make().unwrap();
        for (&key, &value) in keys.iter().zip(&values) {
            plain.set(mc, key, value).unwrap();
        }
        assert_eq!((entries(mc, made), made.len(mc)), (entries(mc, plain), 6));
        // Keys are found by value: another string with the same characters, and another number with the same value.
        assert_eq!((made.get(mc, text(mc, LONG_KEY)), made.get(mc, Value::flonum(mc, 1.5).unwrap()), made.has(mc, Value::char('x'))), (Ok(Some(fix(11))), Ok(Some(fix(15))), Ok(true)));
        assert_eq!((made.get(mc, symbol(mc, "other")), made.get(mc, fix(8)), made.get(mc, Value::FALSE)), (Ok(None), Ok(None), Ok(None)));
        for (position, &key) in keys.iter().enumerate() {
            assert_eq!((shape.position(mc, key), made.found(mc, key)), (Ok(Some(position)), Ok(Some((position, values[position])))));
        }
        assert_eq!((shape.position(mc, symbol(mc, "other")), made.get_at(mc, keys[0], 0), made.get_at(mc, keys[2], 2), made.get_at(mc, keys[2], 0)), (Ok(None), Some(fix(10)), Some(fix(12)), None));
        // A shape is not a table, and a table is not a shape.
        assert!(Table::of(shape.value(mc)).is_none() && Shape::of(made.value(mc)).is_none() && Shape::of(shape.value(mc)) == Some(shape));
    });
}

/// The tables of a shape share its index and nothing else. Whatever a program does to one of them, the others and the shape stay as they were.
#[test]
fn changes_to_a_table_of_a_shape_do_not_reach_the_others() {
    arena().mutate(|mc| {
        let shape = shape_of(mc, &["x", "y", "z"]);
        let (first, second) = (shaped(mc, shape, &[Some(1), Some(2), Some(3)]), shaped(mc, shape, &[Some(4), Some(5), Some(6)]));
        let (x, y, w) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "w"));
        // A new value for a key stays in its table.
        first.set(mc, y, fix(20)).unwrap();
        assert_eq!((named(mc, first), named(mc, second)), (pairs_of(&[("x", 1), ("y", 20), ("z", 3)]), pairs_of(&[("x", 4), ("y", 5), ("z", 6)])));
        // A new key is added at the end, as in any table.
        first.set(mc, w, fix(4)).unwrap();
        assert_eq!((named(mc, first), second.get(mc, w), second.len(mc)), (pairs_of(&[("x", 1), ("y", 20), ("z", 3), ("w", 4)]), Ok(None), 3));
        // A removed key that is set again is a new entry at the end.
        assert_eq!((first.delete(mc, x), first.get(mc, x)), (Ok(true), Ok(None)));
        first.set(mc, x, fix(10)).unwrap();
        assert_eq!(named(mc, first), pairs_of(&[("y", 20), ("z", 3), ("w", 4), ("x", 10)]));
        assert_eq!((second.delete(mc, y), second.delete(mc, y)), (Ok(true), Ok(false)));
        assert_eq!(named(mc, second), pairs_of(&[("x", 4), ("z", 6)]));
        second.set(mc, y, fix(9)).unwrap();
        assert_eq!(named(mc, second), pairs_of(&[("x", 4), ("z", 6), ("y", 9)]));
        // Many more keys, and a table that is emptied, change nothing for the shape.
        for extra in 0..500 {
            first.set(mc, fix(extra), fix(extra)).unwrap();
        }
        second.clear(mc).unwrap();
        second.set(mc, w, fix(1)).unwrap();
        assert_eq!((first.len(mc), first.get(mc, fix(499)), first.get(mc, symbol(mc, "z")), named(mc, second)), (504, Ok(Some(fix(499))), Ok(Some(fix(3))), pairs_of(&[("w", 1)])));
        // A table made from the shape afterwards is as the first ones were.
        let third = shaped(mc, shape, &[Some(7), Some(8), Some(9)]);
        assert_eq!((named(mc, third), third.found(mc, symbol(mc, "z")), third.get(mc, w)), (pairs_of(&[("x", 7), ("y", 8), ("z", 9)]), Ok(Some((2, fix(9)))), Ok(None)));
    });
}

/// A key that is given no value is not in the table. Setting it later adds it at the end, as for any key that the table does not have.
#[test]
fn a_table_of_a_shape_leaves_out_the_keys_without_a_value() {
    arena().mutate(|mc| {
        let shape = shape_of(mc, &["x", "y", "z"]);
        let (y, z) = (symbol(mc, "y"), symbol(mc, "z"));
        let table = shaped(mc, shape, &[Some(1), None, Some(3)]);
        assert_eq!((named(mc, table), table.len(mc), table.get(mc, y), table.has(mc, y), table.found(mc, z)), (pairs_of(&[("x", 1), ("z", 3)]), 2, Ok(None), Ok(false), Ok(Some((2, fix(3))))));
        assert_eq!((table.get_at(mc, y, 1), table.delete(mc, y)), (None, Ok(false)));
        table.set(mc, y, fix(2)).unwrap();
        assert_eq!(named(mc, table), pairs_of(&[("x", 1), ("z", 3), ("y", 2)]));
        // Keys past the values given are left out, and values past the keys are ignored.
        assert_eq!(named(mc, shaped(mc, shape, &[Some(1)])), pairs_of(&[("x", 1)]));
        assert_eq!(named(mc, shaped(mc, shape, &[Some(1), Some(2), Some(3), Some(4)])), pairs_of(&[("x", 1), ("y", 2), ("z", 3)]));
        assert_eq!((shaped(mc, shape, &[]).len(mc), shaped(mc, shape, &[None, None, None]).len(mc)), (0, 0));
        // A shape with no keys makes empty tables that grow like any other.
        let empty = shape_of(mc, &[]);
        let grown = shaped(mc, empty, &[]);
        assert_eq!((empty.len(mc), empty.is_empty(mc), grown.len(mc), grown.get(mc, y)), (0, true, 0, Ok(None)));
        grown.set(mc, y, fix(5)).unwrap();
        assert_eq!(named(mc, grown), pairs_of(&[("y", 5)]));
    });
}

/// The keys of a shape are different keys, and none of them is compared by identity.
#[test]
fn a_shape_takes_keys_that_are_compared_by_value_once_each() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (x, y) = (symbol(mc, "x"), symbol(mc, "y"));
        assert_eq!(tables.shape(&[x, y, x]).err(), Some(ShapeError::Duplicate(2)));
        // Two strings with the same characters are one key, and so are two numbers with the same value.
        assert_eq!(tables.shape(&[text(mc, LONG_KEY), x, text(mc, LONG_KEY)]).err(), Some(ShapeError::Duplicate(2)));
        assert_eq!(tables.shape(&[Value::flonum(mc, 2.5).unwrap(), Value::flonum(mc, 2.5).unwrap()]).err(), Some(ShapeError::Duplicate(1)));
        // The number 1 and the number 1.0 are two keys, and a symbol is not the string of its name.
        assert!(tables.shape(&[fix(1), Value::flonum(mc, 1.0).unwrap(), x, text(mc, "x")]).is_ok());
        let pair = Pairs::new(mc).cons(fix(1), Value::NULL).unwrap().value(mc);
        assert_eq!(tables.shape(&[x, pair]).err(), Some(ShapeError::Identity(1)));
        assert_eq!(tables.shape(&[tables.make().unwrap().value(mc)]).err(), Some(ShapeError::Identity(0)));
        // External references compare by value, so they can be keys of a shape.
        assert!(tables.shape(&[user(mc, USER_ID, 7), user(mc, USER_ID, 8)]).is_ok());
        assert_eq!(tables.shape(&[user(mc, USER_ID, 7), user(mc, USER_ID, 7)]).err(), Some(ShapeError::Duplicate(1)));
    });
}

/// A table of a shape takes less than half the memory of a table that is filled key by key, and it still finds its keys after a collection has moved every object.
#[test]
fn tables_of_a_shape_are_small_and_survive_moving_collections() {
    const NAMES: [&str; 6] = ["id", "content", "author", "channel", "guild", "pinned"];
    const COUNT: usize = 4000;
    fn fill(arena: &mut Arena, with_shape: bool) -> usize {
        arena.collect();
        let before = arena.used();
        arena.mutate(|mc| {
            let tables = Tables::new(mc);
            let shape = shape_of(mc, &NAMES);
            let keep = crate::vector::Vectors::new(mc).make(COUNT + 1, Value::NULL).unwrap();
            keep.items(mc).set(mc, COUNT, shape.value(mc));
            for number in 0..COUNT {
                let table = if with_shape {
                    tables.shaped(shape, (0..NAMES.len()).map(|field| Some(fix((number * 10 + field) as i64)))).unwrap()
                } else {
                    let table = tables.make().unwrap();
                    for (field, name) in NAMES.iter().enumerate() {
                        table.set(mc, symbol(mc, name), fix((number * 10 + field) as i64)).unwrap();
                    }
                    table
                };
                keep.items(mc).set(mc, number, table.value(mc));
            }
            mc.set_root(1, keep.value(mc));
        });
        arena.collect();
        arena.used() - before
    }
    let plain = fill(&mut arena(), false);
    let mut arena = arena();
    let small = fill(&mut arena, true);
    assert!(small * 2 < plain, "{small} bytes with a shape, {plain} bytes without");
    for round in 0..2 {
        arena.set_evacuate_all(true);
        arena.collect();
        arena.mutate(|mc| {
            let keep = crate::vector::AnyVector::of(mc.root(1)).unwrap();
            let shape = Shape::of(keep.get(mc, COUNT).unwrap()).unwrap();
            for number in (0..COUNT).step_by(37) {
                let table = Table::of(keep.get(mc, number).unwrap()).unwrap();
                assert!(!table.is_stale(mc), "round {round}");
                for (field, name) in NAMES.iter().enumerate() {
                    assert_eq!(table.found(mc, symbol(mc, name)), Ok(Some((field, fix((number * 10 + field) as i64)))), "round {round}");
                }
            }
            assert_eq!(named(mc, shaped(mc, shape, &[Some(1), Some(2), Some(3), Some(4), Some(5), Some(6)])).len(), 6);
        });
    }
}

/// The arena has one shape for each sequence of keys. A shape is reached from the shape with no keys by adding its keys in order, whichever way it is asked for.
#[test]
fn a_sequence_of_keys_has_one_shape() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (x, y, z) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "z"));
        let root = tables.root().unwrap();
        assert_eq!((root.len(mc), root.is_empty(mc), root.parent(mc), tables.shape(&[]).ok(), root.key(mc, 0), root.position(mc, x)), (0, true, None, Some(root), None, Ok(None)));
        let first = tables.shape(&[x, y]).unwrap();
        assert_eq!((tables.shape(&[x, y]).ok(), root.child(mc, x).unwrap().child(mc, y).ok()), (Some(first), Some(first)));
        assert_eq!((first.parent(mc), first.parent(mc).unwrap().parent(mc)), (tables.shape(&[x]).ok(), Some(root)));
        // The order of the keys is part of the shape, and one shape can be extended by several keys.
        let (swapped, other, longer) = (tables.shape(&[y, x]).unwrap(), tables.shape(&[x, z]).unwrap(), tables.shape(&[x, y, z]).unwrap());
        assert!(swapped != first && other != first && longer != first && other.parent(mc) == first.parent(mc) && longer.parent(mc) == Some(first));
        // A shape has its own keys only, though a shape and the shapes made from it can share their arrays.
        assert_eq!((first.len(mc), first.position(mc, z), first.key(mc, 2), longer.position(mc, z), longer.key(mc, 2)), (2, Ok(None), None, Ok(Some(2)), Some(z)));
        assert_eq!((other.position(mc, y), other.position(mc, z), other.key(mc, 1), swapped.position(mc, x), swapped.key(mc, 0)), (Ok(None), Ok(Some(1)), Some(z), Ok(Some(1)), Some(y)));
        let single = tables.shape(&[x]).unwrap();
        assert_eq!((single.len(mc), single.position(mc, y), single.position(mc, z), single.key(mc, 1)), (1, Ok(None), Ok(None), None));
        // A shape keeps every shape that was made from it findable, however many there are.
        let made: Vec<Shape> = (0..50).map(|number| root.child(mc, fix(number)).unwrap()).collect();
        for (number, &shape) in made.iter().enumerate() {
            assert_eq!((root.child(mc, fix(number as i64)).ok(), shape.key(mc, 0), shape.len(mc)), (Some(shape), Some(fix(number as i64)), 1));
        }
        assert_eq!(tables.shape(&[x, y]).ok(), Some(first));
        // A key that a shape cannot take is reported with the position it would have had.
        let pair = Pairs::new(mc).cons(fix(1), Value::NULL).unwrap().value(mc);
        assert_eq!((first.child(mc, x).err(), first.child(mc, pair).err(), root.child(mc, Value::BROKEN).err()), (Some(ShapeError::Duplicate(2)), Some(ShapeError::Identity(2)), Some(ShapeError::Identity(0))));
        // A shape has at most `SHAPE_KEYS` keys.
        let keys: Vec<Value> = (100..100 + SHAPE_KEYS as i64 + 1).map(fix).collect();
        let full = tables.shape(&keys[..SHAPE_KEYS]).unwrap();
        assert_eq!((full.len(mc), full.position(mc, keys[SHAPE_KEYS - 1]), tables.shape(&keys).err(), full.child(mc, x).err()), (SHAPE_KEYS, Ok(Some(SHAPE_KEYS - 1)), Some(ShapeError::TooMany(SHAPE_KEYS)), Some(ShapeError::TooMany(SHAPE_KEYS))));
    });
}

/// A shape that nothing uses is collected, and is made again when it is asked for. A shape that is in use keeps the shapes it was reached through.
#[test]
fn unused_shapes_are_collected_and_used_ones_stay_reachable() {
    const NAMES: [&str; 5] = ["a", "b", "c", "d", "e"];
    let mut arena = arena();
    arena.mutate(|mc| {
        let kept = shape_of(mc, &NAMES);
        // Other shapes that branch off the kept chain at every length, and are then dropped.
        for length in 0..NAMES.len() {
            let mut names = NAMES[..length].to_vec();
            names.extend(["p", "q", "r"]);
            assert_eq!(shape_of(mc, &names).len(mc), length + 3);
        }
        mc.set_root(1, shaped(mc, kept, &[Some(1), Some(2), Some(3), Some(4), Some(5)]).value(mc));
    });
    for round in 0..3 {
        arena.set_evacuate_all(true);
        arena.collect();
        arena.mutate(|mc| {
            let table = Table::of(mc.root(1)).unwrap();
            let kept = table.shape(mc).unwrap();
            // The table's shape is still the one shape of its keys, and so is each shape on the way to it.
            assert_eq!((shape_of(mc, &NAMES), named(mc, table)), (kept, pairs_of(&[("a", 1), ("b", 2), ("c", 3), ("d", 4), ("e", 5)])), "round {round}");
            let mut shape = kept;
            for length in (0..NAMES.len()).rev() {
                shape = shape.parent(mc).unwrap();
                assert_eq!((shape_of(mc, &NAMES[..length]), shape.len(mc)), (shape, length), "round {round}");
            }
            // The dropped branches are made again, and work.
            let again = shape_of(mc, &["a", "b", "p", "q", "r"]);
            assert_eq!((again.len(mc), again.position(mc, symbol(mc, "q")), again.position(mc, symbol(mc, "c")), named(mc, shaped(mc, again, &[Some(1), None, Some(3), Some(4), Some(5)]))), (5, Ok(Some(3)), Ok(None), pairs_of(&[("a", 1), ("p", 3), ("q", 4), ("r", 5)])), "round {round}");
        });
    }
}

/// A table that gets its keys as fields keeps a shape, and has the shape of every other table that got the same keys in the same order, however that table was made.
#[test]
fn a_table_filled_field_by_field_shares_its_shape() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (x, y, z) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "z"));
        let table = tables.make().unwrap();
        assert_eq!((table.shape(mc), table.len(mc), table.get(mc, x), table.held(mc, 0)), (tables.root().ok(), 0, Ok(None), None));
        assert_eq!((table.field_set(mc, x, fix(1)), table.field_set(mc, y, fix(2)), table.field_set(mc, x, fix(10))), (Ok(0), Ok(1), Ok(0)));
        let second = tables.make().unwrap();
        second.set_field(mc, x, fix(3)).unwrap();
        second.set_field(mc, y, fix(4)).unwrap();
        let both = tables.shape(&[x, y]).unwrap();
        assert_eq!((table.shape(mc), second.shape(mc), shaped(mc, both, &[Some(5), Some(6)]).shape(mc)), (Some(both), Some(both), Some(both)));
        assert_eq!((named(mc, table), named(mc, second), table.len(mc)), (pairs_of(&[("x", 10), ("y", 2)]), pairs_of(&[("x", 3), ("y", 4)]), 2));
        assert_eq!((table.get(mc, y), table.has(mc, z), table.found(mc, y), table.get_at(mc, y, 1), table.get_at(mc, y, 0), table.is_stale(mc)), (Ok(Some(fix(2))), Ok(false), Ok(Some((1, fix(2)))), Some(fix(2)), None, false));
        assert_eq!((table.get_hinted(mc, y, 1, both.value(mc)), second.get_hinted(mc, y, 1, both.value(mc)), table.set_hinted(mc, y, 1, both.value(mc), fix(20)), table.get(mc, y), second.get(mc, y)), (Some(fix(2)), Some(fix(4)), true, Ok(Some(fix(20))), Ok(Some(fix(4)))));
        let held: Vec<_> = (0..5).map(|index| table.held(mc, index)).collect();
        assert_eq!(held, [Some(x), Some(fix(10)), Some(y), Some(fix(20)), None]);
        // A write that remembers the shape with one key more adds that key, while the table has a slot for it.
        let three = tables.shape(&[x, y, z]).unwrap();
        assert_eq!((second.set_hinted(mc, z, 2, three.value(mc), fix(7)), second.shape(mc), named(mc, second), second.len(mc)), (true, Some(three), pairs_of(&[("x", 3), ("y", 4), ("z", 7)]), 3));
        // It does not add a key at another position, or to a table of another shape.
        assert_eq!((table.set_hinted(mc, z, 1, three.value(mc), fix(7)), second.set_hinted(mc, z, 2, three.value(mc), fix(8)), tables.make().unwrap().set_hinted(mc, z, 2, three.value(mc), fix(9)), table.shape(mc), second.get(mc, z)), (false, true, false, Some(both), Ok(Some(fix(8)))));
        // The values array grows as fields are added.
        let wide = tables.make().unwrap();
        let names: Vec<String> = (0..20).map(|number| format!("field{number}")).collect();
        for (number, name) in names.iter().enumerate() {
            assert_eq!(wide.field_set(mc, symbol(mc, name), fix(number as i64)), Ok(number));
        }
        let expected: Vec<(String, i64)> = names.iter().cloned().zip(0..).collect();
        assert_eq!((named(mc, wide), wide.shape(mc).map(|shape| shape.len(mc)), wide.len(mc)), (expected, Some(20), 20));
    });
}

/// A table leaves its shape when a key is added in a way that the shape cannot express. It keeps its entries and their order.
#[test]
fn a_table_leaves_its_shape_for_keys_that_a_shape_cannot_hold() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (x, y, z) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "z"));
        fn fielded<'gc>(mc: &Mutation<'gc>, names: &[&str]) -> Table<'gc> {
            let table = Tables::new(mc).make().unwrap();
            for (number, name) in names.iter().enumerate() {
                table.set_field(mc, symbol(mc, name), fix(number as i64 + 1)).unwrap();
            }
            table
        }
        // A symbol is a field name in a plain write as well. A key of another kind is the key of a map, unless it is set as a field.
        let mapped = fielded(mc, &["x", "y"]);
        mapped.set(mc, y, fix(20)).unwrap();
        mapped.set(mc, z, fix(3)).unwrap();
        assert_eq!((mapped.shape(mc), named(mc, mapped)), (tables.shape(&[x, y, z]).ok(), pairs_of(&[("x", 1), ("y", 20), ("z", 3)])));
        mapped.set_field(mc, fix(7), fix(70)).unwrap();
        assert_eq!(mapped.shape(mc), tables.shape(&[x, y, z, fix(7)]).ok());
        mapped.set(mc, fix(7), fix(71)).unwrap();
        assert_eq!((mapped.shape(mc).map(|shape| shape.len(mc)), mapped.get(mc, fix(7))), (Some(4), Ok(Some(fix(71)))));
        mapped.set(mc, fix(8), fix(80)).unwrap();
        let listed: Vec<_> = mapped.entries(mc).collect();
        assert_eq!((mapped.shape(mc), listed, mapped.found(mc, fix(8)), mapped.get_at(mc, x, 0), mapped.len(mc)), (None, vec![(x, fix(1)), (y, fix(20)), (z, fix(3)), (fix(7), fix(71)), (fix(8), fix(80))], Ok(Some((4, fix(80)))), Some(fix(1)), 5));
        mapped.set(mc, symbol(mc, "w"), fix(4)).unwrap();
        assert_eq!((mapped.shape(mc), mapped.len(mc)), (None, 6));
        // A table that a host fills with symbol keys has the shape of every table filled the same way.
        let plain = tables.make().unwrap();
        plain.set(mc, x, fix(1)).unwrap();
        plain.set(mc, y, fix(2)).unwrap();
        assert_eq!((plain.shape(mc), tables.make().unwrap().set_found(mc, x, fix(1)), named(mc, plain)), (tables.shape(&[x, y]).ok(), Ok(0), pairs_of(&[("x", 1), ("y", 2)])));
        // A table made with all its values takes a new key the same two ways.
        let grown = shaped(mc, tables.shape(&[x]).unwrap(), &[Some(1)]);
        grown.set(mc, y, fix(2)).unwrap();
        assert_eq!((grown.shape(mc), named(mc, grown)), (tables.shape(&[x, y]).ok(), pairs_of(&[("x", 1), ("y", 2)])));
        let keyed = shaped(mc, tables.shape(&[x]).unwrap(), &[Some(1)]);
        keyed.set(mc, fix(2), fix(20)).unwrap();
        assert_eq!((keyed.shape(mc), keyed.get(mc, x), keyed.get(mc, fix(2)), keyed.len(mc)), (None, Ok(Some(fix(1))), Ok(Some(fix(20))), 2));
        // A removed key keeps the shape. Setting it again makes it the last entry, which leaves the shape.
        let removed = fielded(mc, &["x", "y", "z"]);
        assert_eq!((removed.delete(mc, x), removed.delete(mc, x), removed.shape(mc).map(|shape| shape.len(mc)), named(mc, removed), removed.len(mc), removed.get(mc, x)), (Ok(true), Ok(false), Some(3), pairs_of(&[("y", 2), ("z", 3)]), 2, Ok(None)));
        removed.set_field(mc, x, fix(9)).unwrap();
        assert_eq!((removed.shape(mc), named(mc, removed)), (None, pairs_of(&[("y", 2), ("z", 3), ("x", 9)])));
        // A key that is compared by identity.
        let pair = Pairs::new(mc).cons(fix(1), Value::NULL).unwrap().value(mc);
        let keyed = fielded(mc, &["x"]);
        keyed.set_field(mc, pair, fix(2)).unwrap();
        assert_eq!((keyed.shape(mc), keyed.get(mc, pair), keyed.get(mc, x), keyed.len(mc)), (None, Ok(Some(fix(2))), Ok(Some(fix(1))), 2));
        // More keys than a shape has room for.
        let wide = tables.make().unwrap();
        for number in 0..SHAPE_KEYS as i64 {
            wide.set_field(mc, fix(number), fix(number)).unwrap();
        }
        assert_eq!(wide.shape(mc).map(|shape| shape.len(mc)), Some(SHAPE_KEYS));
        wide.set_field(mc, fix(1000), fix(1000)).unwrap();
        assert_eq!((wide.shape(mc), wide.len(mc), wide.get(mc, fix(0)), wide.get(mc, fix(SHAPE_KEYS as i64 - 1)), wide.found(mc, fix(1000))), (None, SHAPE_KEYS + 1, Ok(Some(fix(0))), Ok(Some(fix(SHAPE_KEYS as i64 - 1))), Ok(Some((SHAPE_KEYS, fix(1000))))));
        // An emptied table has no shape, and a table made with room never had one.
        let emptied = fielded(mc, &["x", "y"]);
        emptied.clear(mc).unwrap();
        assert_eq!((emptied.shape(mc), emptied.len(mc), tables.with_room(8).unwrap().shape(mc), tables.with_room(0).unwrap().shape(mc)), (None, 0, None, tables.root().ok()));
        emptied.set_field(mc, z, fix(5)).unwrap();
        assert_eq!(named(mc, emptied), pairs_of(&[("z", 5)]));
        // A table that was made with all its values gains a field and keeps a shape: the shape with that key added.
        let record = shaped(mc, tables.shape(&[x, y]).unwrap(), &[Some(1), Some(2)]);
        let value = record.value(mc);
        assert_eq!((record.field_set(mc, z, fix(3)), record.shape(mc), named(mc, record), record.value(mc) == value), (Ok(2), tables.shape(&[x, y, z]).ok(), pairs_of(&[("x", 1), ("y", 2), ("z", 3)]), true));
        let longer = tables.shape(&[x, y, z]).unwrap();
        assert_eq!((record.get_hinted(mc, z, 2, longer.value(mc)), record.set_hinted(mc, x, 0, longer.value(mc), fix(11)), record.get(mc, x), record.len(mc)), (Some(fix(3)), true, Ok(Some(fix(11))), 3));
    });
}

/// A copy has the entries of its source in the same order, and is a separate table. It has the shape of its source, if the source has one.
#[test]
fn a_copy_keeps_the_entries_and_the_shape() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (x, y, z) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "z"));
        let shape = tables.shape(&[x, y, z]).unwrap();
        // A table made with all its values, and one with a key left out.
        let record = shaped(mc, shape, &[Some(1), None, Some(3)]);
        let copy = record.copy(mc).unwrap();
        assert_eq!((copy.shape(mc), named(mc, copy), copy.len(mc), copy.value(mc) == record.value(mc)), (Some(shape), pairs_of(&[("x", 1), ("z", 3)]), 2, false));
        copy.set(mc, x, fix(10)).unwrap();
        copy.set_field(mc, symbol(mc, "w"), fix(4)).unwrap();
        assert_eq!((named(mc, record), named(mc, copy), copy.shape(mc), record.shape(mc)), (pairs_of(&[("x", 1), ("z", 3)]), pairs_of(&[("x", 10), ("z", 3), ("w", 4)]), tables.shape(&[x, y, z, symbol(mc, "w")]).ok(), Some(shape)));
        // A table filled field by field, and a copy of the copy that grew.
        let fielded = tables.make().unwrap();
        fielded.set_field(mc, x, fix(1)).unwrap();
        fielded.set_field(mc, y, fix(2)).unwrap();
        let (first, second) = (fielded.copy(mc).unwrap(), copy.copy(mc).unwrap());
        assert_eq!((first.shape(mc), named(mc, first), second.shape(mc), named(mc, second)), (tables.shape(&[x, y]).ok(), pairs_of(&[("x", 1), ("y", 2)]), copy.shape(mc), pairs_of(&[("x", 10), ("z", 3), ("w", 4)])));
        // A table with keys of its own, with a removed entry and a key compared by identity.
        let pair = Pairs::new(mc).cons(fix(1), Value::NULL).unwrap().value(mc);
        let mapped = tables.with_room(4).unwrap();
        for (key, value) in [(fix(5), fix(50)), (x, fix(1)), (pair, fix(7)), (fix(6), fix(60))] {
            mapped.set(mc, key, value).unwrap();
        }
        mapped.delete(mc, x).unwrap();
        let copy = mapped.copy(mc).unwrap();
        let listed: Vec<_> = copy.entries(mc).collect();
        assert_eq!((copy.shape(mc), listed, copy.get(mc, pair), copy.len(mc)), (None, vec![(fix(5), fix(50)), (pair, fix(7)), (fix(6), fix(60))], Ok(Some(fix(7))), 3));
        // An empty table.
        let empty = tables.make().unwrap().copy(mc).unwrap();
        assert_eq!((empty.len(mc), empty.field_set(mc, x, fix(1)), named(mc, empty)), (0, Ok(0), pairs_of(&[("x", 1)])));
    });
}

/// A table of a shape with a meta table has a meta twin of the shape, which every table of the shape with that meta table shares.
/// Only [`TWINS`] twins are shared; past them, a table keeps its shape and the meta table in a word of its own.
#[test]
fn tables_of_a_shape_with_one_meta_table_share_a_shape() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (x, y, w) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "w"));
        let shape = shape_of(mc, &["x", "y"]);
        let (first, second, other) = (shaped(mc, shape, &[Some(1), Some(2)]), shaped(mc, shape, &[Some(3), None]), shaped(mc, shape, &[Some(5), Some(6)]));
        let (meta, another) = (tables.make().unwrap(), tables.make().unwrap());
        for (table, meta) in [(first, meta), (second, meta), (other, another)] {
            table.set_meta(mc, Some(meta)).unwrap();
        }
        let twin = first.shape(mc).unwrap();
        assert_eq!((twin != shape, second.shape(mc), other.shape(mc) != Some(twin), first.meta(mc), other.meta(mc)), (true, Some(twin), true, meta.value(mc), another.value(mc)));
        // A read finds the key by position in the twin, which has the shape's keys.
        let (place, value) = first.find(mc, y).unwrap().unwrap();
        assert_eq!((place.shape, place.position, value, first.get_hinted(mc, y, 1, twin.value(mc)), first.set_hinted(mc, x, 0, twin.value(mc), fix(10))), (Some(twin), 1, fix(2), Some(fix(2)), true));
        // A copy, a frozen table and a table that grew past its shape keep the meta table.
        let copy = first.copy(mc).unwrap();
        assert_eq!((copy.shape(mc), copy.meta(mc), named(mc, copy)), (Some(twin), meta.value(mc), pairs_of(&[("x", 10), ("y", 2)])));
        copy.freeze(mc).unwrap();
        assert_eq!((copy.meta(mc), copy.get(mc, x), copy.set_meta(mc, None)), (meta.value(mc), Ok(Some(fix(10))), Err(TableError::Immutable)));
        second.set_field(mc, w, fix(4)).unwrap();
        assert_eq!((second.meta(mc), named(mc, second), second.shape(mc)), (meta.value(mc), pairs_of(&[("x", 3), ("w", 4)]), tables.shape(&[x, y, w]).ok()));
        second.clear(mc).unwrap();
        assert_eq!(second.meta(mc), meta.value(mc));
        // Clearing the meta table gives the shape back.
        first.set_meta(mc, None).unwrap();
        assert_eq!((first.shape(mc), first.meta(mc), first.get_hinted(mc, x, 0, shape.value(mc))), (Some(shape), Value::FALSE, Some(fix(10))));
        // A table with a meta table never moves to a twin by a write that a shape-extending hint remembers.
        let grown = tables.make().unwrap();
        grown.set_field(mc, x, fix(1)).unwrap();
        assert!(!grown.set_hinted(mc, y, 1, twin.value(mc), fix(2)));
        assert_ne!(grown.shape(mc), Some(twin));
        // Past the shared twins, each table keeps the plain shape.
        let mut made = Vec::new();
        for number in 0..TWINS + 2 {
            let table = shaped(mc, shape, &[Some(number as i64), None]);
            let meta = tables.make().unwrap();
            table.set_meta(mc, Some(meta)).unwrap();
            made.push((table, meta));
        }
        let (last, last_meta) = made[TWINS + 1];
        assert_eq!((last.shape(mc), last.meta(mc), last.get_hinted(mc, x, 0, shape.value(mc))), (Some(shape), last_meta.value(mc), Some(fix((TWINS + 1) as i64))));
    });
}

/// Equal strings are one string, so tables that are given the same text as a field name share a shape. A long key is stored as its interned string. External references are shared as keys only if they are the same object.
#[test]
fn equal_strings_are_one_key_of_a_shape() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let strings = Strings::new(mc);
        let (first_key, second_key) = (text(mc, LONG_KEY), text(mc, LONG_KEY));
        assert!(first_key == second_key);
        let (first, second) = (tables.make().unwrap(), tables.make().unwrap());
        first.set_field(mc, first_key, fix(1)).unwrap();
        second.set_field(mc, second_key, fix(2)).unwrap();
        assert!(first.shape(mc).is_some() && first.shape(mc) == second.shape(mc));
        assert_eq!((tables.shape(&[text(mc, LONG_KEY)]).ok(), first.get(mc, second_key), entries(mc, second)), (first.shape(mc), Ok(Some(fix(1))), vec![(first_key, fix(2))]));
        // A long key that concatenation made is stored as its interned string, in a table with a shape and in a table with keys of its own. Every string with its characters finds the entry.
        let (head, tail) = ("a long key ".repeat(60), "that is long".to_string());
        let joined = concat(&strings, strings.string(text(mc, &head)).unwrap(), strings.string(text(mc, &tail)).unwrap()).unwrap();
        let (fielded, mapped) = (tables.make().unwrap(), tables.with_room(4).unwrap());
        fielded.set_field(mc, joined.value(), fix(1)).unwrap();
        mapped.set(mc, joined.value(), fix(2)).unwrap();
        // The key is the interned string of its characters, so it is the key that the tables hold. A string that is made with them is another object, and finds the entries.
        let flat = text(mc, &format!("{head}{tail}"));
        assert!(flat != joined.value() && strings.is_interned(joined));
        assert_eq!((entries(mc, fielded), entries(mc, mapped), tables.shape(&[joined.value()]).ok()), (vec![(joined.value(), fix(1))], vec![(joined.value(), fix(2))], fielded.shape(mc)));
        let again = concat(&strings, strings.string(text(mc, &head[..330])).unwrap(), strings.string(text(mc, &format!("{}{tail}", &head[330..]))).unwrap()).unwrap();
        assert_eq!((fielded.get(mc, joined.value()), mapped.get(mc, again.value()), mapped.get(mc, flat), mapped.has(mc, text(mc, &head))), (Ok(Some(fix(1))), Ok(Some(fix(2))), Ok(Some(fix(2))), Ok(false)));
        // Numbers that are objects are shared by value as well.
        let (third, fourth) = (tables.make().unwrap(), tables.make().unwrap());
        third.set_field(mc, Value::flonum(mc, 2.5).unwrap(), fix(3)).unwrap();
        fourth.set_field(mc, Value::flonum(mc, 2.5).unwrap(), fix(4)).unwrap();
        assert!(third.shape(mc).is_some() && third.shape(mc) == fourth.shape(mc));
        // Two equal external references are one key of a table. As field names they are shared only if they are the same object, so each table lists the reference it was given.
        let (ann, same_ann) = (user(mc, USER_ID, 7), user(mc, USER_ID, 7));
        let (fifth, sixth, seventh) = (tables.make().unwrap(), tables.make().unwrap(), tables.make().unwrap());
        fifth.set_field(mc, ann, fix(5)).unwrap();
        sixth.set_field(mc, same_ann, fix(6)).unwrap();
        seventh.set_field(mc, ann, fix(7)).unwrap();
        assert!(fifth.shape(mc).is_some() && sixth.shape(mc).is_some() && fifth.shape(mc) != sixth.shape(mc) && fifth.shape(mc) == seventh.shape(mc));
        assert_eq!((entries(mc, fifth), entries(mc, sixth), sixth.get(mc, ann), fifth.field_set(mc, same_ann, fix(50)), entries(mc, fifth)), (vec![(ann, fix(5))], vec![(same_ann, fix(6))], Ok(Some(fix(6))), Ok(0), vec![(ann, fix(50))]));
    });
}

/// A shape can have thousands of shapes made from it. Each of them is found again, also after a collection has removed most of them.
#[test]
fn a_shape_with_many_children_finds_each_of_them() {
    const MANY: i64 = 3000;
    let mut arena = arena();
    arena.mutate(|mc| {
        let tables = Tables::new(mc);
        let root = tables.root().unwrap();
        let made: Vec<Shape> = (0..MANY).map(|number| root.child(mc, fix(number)).unwrap()).collect();
        for (number, &shape) in made.iter().enumerate() {
            assert_eq!((root.child(mc, fix(number as i64)).ok(), shape.key(mc, 0), shape.child(mc, fix(-1)).unwrap().parent(mc)), (Some(shape), Some(fix(number as i64)), Some(shape)));
        }
        // One shape in ten stays in use, by a table that the arena keeps.
        let mut kept = Value::NULL;
        for number in (0..MANY).step_by(10) {
            let table = tables.make().unwrap();
            table.set_field(mc, fix(number), fix(number)).unwrap();
            kept = Pairs::new(mc).cons(table.value(mc), kept).unwrap().value(mc);
        }
        mc.set_root(1, kept);
    });
    for round in 0..3 {
        arena.set_evacuate_all(true);
        arena.collect();
        arena.mutate(|mc| {
            let root = Tables::new(mc).root().unwrap();
            let mut tables = 0;
            for value in Pairs::new(mc).elements(mc.root(1)) {
                let table = Table::of(value).unwrap();
                let key = table.held(mc, 0).unwrap();
                assert_eq!((root.child(mc, key).ok(), table.get(mc, key)), (table.shape(mc), Ok(Some(key))), "round {round}");
                tables += 1;
            }
            assert_eq!(tables, MANY / 10);
            // The shapes that were collected are made again, and each is found again.
            for number in (0..MANY).rev() {
                let shape = root.child(mc, fix(number)).unwrap();
                assert_eq!((root.child(mc, fix(number)).ok(), shape.key(mc, 0), shape.len(mc)), (Some(shape), Some(fix(number)), 1), "round {round}");
            }
        });
    }
}

/// A lookup returns the place of its key: the shape that the position belongs to, or no shape for a position whose key has to be compared. A write returns the place of the entry it set.
#[test]
fn a_lookup_returns_the_shape_with_the_position() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (x, y, z) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "z"));
        let (one, two, three) = (tables.shape(&[x]).unwrap(), tables.shape(&[x, y]).unwrap(), tables.shape(&[x, y, z]).unwrap());
        fn place<'gc>(shape: Option<Shape<'gc>>, position: usize) -> Place<'gc> {
            Place { shape, position }
        }
        // A table made with all its values. A key that it gains as a field moves it to the next shape, which the write returns.
        let record = shaped(mc, two, &[Some(1), Some(2)]);
        assert_eq!((record.find(mc, y), record.set_finding(mc, x, fix(10)), record.find(mc, z)), (Ok(Some((place(Some(two), 1), fix(2)))), Ok(place(Some(two), 0)), Ok(None)));
        assert_eq!((record.set_field(mc, z, fix(3)), record.find(mc, x), record.find_from(mc, z, 0)), (Ok(place(Some(three), 2)), Ok(Some((place(Some(three), 0), fix(10)))), Ok(Some((place(Some(three), 2), fix(3))))));
        // A table that is filled field by field.
        let fielded = tables.make().unwrap();
        assert_eq!((fielded.set_finding(mc, x, fix(1)), fielded.set_field(mc, y, fix(2)), fielded.set_finding(mc, x, fix(11)), fielded.find(mc, y)), (Ok(place(Some(one), 0)), Ok(place(Some(two), 1)), Ok(place(Some(two), 0)), Ok(Some((place(Some(two), 1), fix(2))))));
        // A key that is not a field name gives the table keys of its own. Its places have no shape from then on.
        assert_eq!((fielded.set_finding(mc, fix(7), fix(70)), fielded.find(mc, y), fielded.set_field(mc, z, fix(3)), fielded.shape(mc)), (Ok(place(None, 2)), Ok(Some((place(None, 1), fix(2)))), Ok(place(None, 3)), None));
        // A place is enough to read the key again, in the same table and in another table of the shape.
        let other = shaped(mc, three, &[Some(4), Some(5), Some(6)]);
        let (found, _) = record.find(mc, z).unwrap().unwrap();
        let remembered = found.shape.map_or(Value::FALSE, |shape| shape.value(mc));
        assert_eq!((record.get_hinted(mc, z, found.position, remembered), other.get_hinted(mc, z, found.position, remembered), fielded.get_hinted(mc, z, found.position, remembered)), (Some(fix(3)), Some(fix(6)), None));
    });
}

/// A read that remembers the shape of the table in which it found its key reads the next table of that shape by position alone. For any other table it compares the key at the position.
#[test]
fn a_read_that_remembers_a_shape_finds_its_key_by_position() {
    arena().mutate(|mc| {
        let (first, second) = (shape_of(mc, &["x", "y", "z"]), shape_of(mc, &["y", "x"]));
        let (x, y, w) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "w"));
        let table = shaped(mc, first, &[Some(1), Some(2), None]);
        assert_eq!((table.shape(mc), table.len(mc)), (Some(first), 2));
        assert_eq!((table.get_hinted(mc, y, 1, first.value(mc)), table.get_hinted(mc, x, 0, first.value(mc))), (Some(fix(2)), Some(fix(1))));
        // With the remembered shape the key is not looked at: the caller only ever passes the position it found that key at.
        assert_eq!(table.get_hinted(mc, w, 1, first.value(mc)), Some(fix(2)));
        // A key that the table does not have, and a position past the keys of the shape, have no value.
        assert_eq!((table.get_hinted(mc, symbol(mc, "z"), 2, first.value(mc)), table.get_hinted(mc, y, 3, first.value(mc))), (None, None));
        // A table of another shape is read at the position only if its key there is the key.
        let other = shaped(mc, second, &[Some(10), Some(20)]);
        assert_eq!((other.get_hinted(mc, y, 1, first.value(mc)), other.get_hinted(mc, y, 0, first.value(mc)), other.get_hinted(mc, x, 1, Value::FALSE)), (None, Some(fix(10)), Some(fix(20))));
        // A write through a remembered shape replaces the value, and does not add a key that the table lacks.
        assert_eq!((table.set_hinted(mc, y, 1, first.value(mc), fix(22)), table.set_hinted(mc, symbol(mc, "z"), 2, first.value(mc), fix(3)), other.set_hinted(mc, y, 1, first.value(mc), fix(5))), (true, false, false));
        assert_eq!((named(mc, table), named(mc, other)), (pairs_of(&[("x", 1), ("y", 22)]), pairs_of(&[("y", 10), ("x", 20)])));
        // A table with keys of its own has no shape. Its keys are compared whatever shape is passed.
        let plain = Tables::new(mc).with_room(4).unwrap();
        plain.set(mc, x, fix(7)).unwrap();
        assert_eq!((plain.shape(mc), plain.get_hinted(mc, x, 0, first.value(mc)), plain.get_hinted(mc, y, 0, first.value(mc)), plain.set_hinted(mc, x, 0, first.value(mc), fix(8))), (None, Some(fix(7)), None, true));
    });
}

/// A table of a shape keeps its shape while its keys are changed or removed. A removed key that is set again moves its entries to an ordinary table, and the table works on as before.
#[test]
fn a_table_of_a_shape_gives_up_its_shape_when_a_removed_key_is_set_again() {
    arena().mutate(|mc| {
        let shape = shape_of(mc, &["x", "y", "z"]);
        let (x, y, z, w) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "z"), symbol(mc, "w"));
        let table = shaped(mc, shape, &[Some(1), Some(2), Some(3)]);
        let value = table.value(mc);
        table.set(mc, y, fix(20)).unwrap();
        assert_eq!((table.delete(mc, x), table.shape(mc), table.len(mc)), (Ok(true), Some(shape), 2));
        // Slots are read as keys and values in turn. Both slots of the removed key read as unused.
        let held: Vec<_> = (0..7).map(|index| table.held(mc, index)).collect();
        assert_eq!(held, [Some(Value::BROKEN), Some(Value::BROKEN), Some(y), Some(fix(20)), Some(z), Some(fix(3)), None]);
        // The removed key comes back as a new last entry, which the shape cannot express.
        table.set(mc, x, fix(10)).unwrap();
        assert_eq!((table.shape(mc), named(mc, table), table.value(mc) == value, Table::of(value) == Some(table)), (None, pairs_of(&[("y", 20), ("z", 3), ("x", 10)]), true, true));
        // Reads and writes that remember the old shape and positions still give right answers.
        assert_eq!((table.get_hinted(mc, y, 1, shape.value(mc)), table.get_hinted(mc, y, 0, shape.value(mc)), table.get_at(mc, x, 2), table.found(mc, z)), (None, Some(fix(20)), Some(fix(10)), Ok(Some((1, fix(3))))));
        assert_eq!((table.set_hinted(mc, z, 1, shape.value(mc), fix(30)), table.set_hinted(mc, z, 2, shape.value(mc), fix(31)), table.get(mc, z)), (true, false, Ok(Some(fix(30)))));
        table.set(mc, w, fix(4)).unwrap();
        assert_eq!((table.delete(mc, y), named(mc, table), table.len(mc), table.is_stale(mc)), (Ok(true), pairs_of(&[("z", 30), ("x", 10), ("w", 4)]), 3, false));
        // An emptied table of a shape has no shape either, and takes new entries.
        let emptied = shaped(mc, shape, &[Some(1), Some(2), Some(3)]);
        emptied.clear(mc).unwrap();
        assert_eq!((emptied.shape(mc), emptied.len(mc), emptied.get(mc, x), emptied.get_hinted(mc, x, 0, shape.value(mc)), emptied.held(mc, 0)), (None, 0, Ok(None), None, None));
        emptied.set(mc, z, fix(9)).unwrap();
        assert_eq!(named(mc, emptied), pairs_of(&[("z", 9)]));
    });
}

#[test]
fn held_values_are_read_by_position() {
    arena().mutate(|mc| {
        let table = Tables::new(mc).make().unwrap();
        assert_eq!(table.held(mc, 0), None);
        for key in 0..3 {
            table.set(mc, fix(key), fix(key + 10)).unwrap();
        }
        table.delete(mc, fix(1)).unwrap();
        let held: Vec<_> = (0..7).map(|index| table.held(mc, index)).collect();
        assert_eq!(held, [Some(fix(0)), Some(fix(10)), Some(Value::BROKEN), Some(Value::BROKEN), Some(fix(2)), Some(fix(12)), None]);
    });
}

/// A key that is a string outside the arena is stored as it is: the table keeps that string, and copies no character. A string made with its characters, one joined from two halves and another string outside the arena with them find the entry.
#[test]
fn a_string_outside_the_arena_is_a_key_as_itself() {
    arena().mutate(|mc| {
        let (tables, strings) = (Tables::new(mc), Strings::new(mc));
        let name = format!("{}and is long", "a key that is kept outside the arena, ".repeat(16));
        let outside = strings.stored(&name).unwrap();
        assert!(strings.is_external(outside) && !strings.is_interned(outside));
        let (fielded, mapped) = (tables.make().unwrap(), tables.with_room(4).unwrap());
        fielded.set_field(mc, outside.value(), fix(1)).unwrap();
        mapped.set(mc, outside.value(), fix(2)).unwrap();
        assert!(strings.is_interned(outside) && strings.is_external(outside));
        assert_eq!((entries(mc, fielded), entries(mc, mapped), tables.shape(&[outside.value()]).ok()), (vec![(outside.value(), fix(1))], vec![(outside.value(), fix(2))], fielded.shape(mc)));
        // The same text in three other forms.
        let flat = text(mc, &name);
        let joined = concat(&strings, strings.string(text(mc, &name[..300])).unwrap(), strings.string(text(mc, &name[300..])).unwrap()).unwrap();
        let second = strings.stored(&name).unwrap();
        assert!(flat != outside.value() && joined != outside && second != outside);
        assert_eq!((fielded.get(mc, flat), mapped.get(mc, joined.value()), mapped.get(mc, second.value()), fielded.get(mc, second.value())), (Ok(Some(fix(1))), Ok(Some(fix(2))), Ok(Some(fix(2))), Ok(Some(fix(1)))));
        // A write through another form changes the entry, and the key stays the first string.
        mapped.set(mc, second.value(), fix(3)).unwrap();
        assert_eq!((entries(mc, mapped), mapped.has(mc, text(mc, &name[1..]))), (vec![(outside.value(), fix(3))], Ok(false)));
    });
}


/// Returns the index array of the map-mode table `table`, as a value to compare.
fn index_of<'gc>(mc: &Mutation<'gc>, table: Table<'gc>) -> Option<Value<'gc>> {
    let Kept::Inside(inside) = table.0 else { return None };
    Some(Value::object(mc, inside.0.index(mc)?))
}

/// A table that deletes a key for each key it adds keeps its arrays: each rebuild moves the entries to the front of the same
/// arrays. The entries stay in insertion order, and every key is found.
#[test]
fn a_table_that_deletes_as_it_adds_keeps_its_arrays() {
    arena().mutate(|mc| {
        let table = Tables::new(mc).with_room(1).unwrap();
        for number in 0..255 {
            table.set(mc, fix(number), fix(-number)).unwrap();
        }
        let mut index = None;
        for number in 0..20_000 {
            table.delete(mc, fix(number)).unwrap();
            table.set(mc, fix(number + 255), fix(-number)).unwrap();
            if number == 2_000 {
                index = index_of(mc, table);
            }
        }
        // The index has room for twice the keys, so a rebuild comes only after as many inserts as the table holds.
        let Kept::Inside(inside) = table.0 else { panic!("a table with room is in map mode") };
        assert_eq!((index_of(mc, table) == index, inside.parts(mc).unwrap().index.len()), (true, 1024));
        let keys: Vec<_> = entries(mc, table).into_iter().map(|(key, _)| key).collect();
        assert_eq!(keys, (20_000..20_255).map(fix).collect::<Vec<_>>());
        for number in 20_000..20_255 {
            assert_eq!(table.get(mc, fix(number)), Ok(Some(fix(255 - number))));
        }
        assert_eq!(table.get(mc, fix(19_999)), Ok(None));
    });
}

/// Returns the integer `2^100 + number`, a key that costs work to hash.
fn big<'gc>(mc: &Mutation<'gc>, number: i64) -> Value<'gc> {
    Ints(&Nums::new(mc)).from_i128((1 << 100) + i128::from(number)).unwrap().value()
}

/// A rebuild in place that runs out of work while it hashes the keys again leaves the table whole: the next access builds the
/// index again, and the table still finds every key.
#[test]
fn a_rebuild_that_runs_out_of_work_still_finds_every_key() {
    arena().mutate(|mc| {
        let table = Tables::new(mc).with_room(1).unwrap();
        let Kept::Inside(inside) = table.0 else { panic!("a table with room is in map mode") };
        for number in 0..255 {
            table.set(mc, big(mc, number), fix(number)).unwrap();
        }
        // Each key deleted and added moves the table towards a rebuild. Once the index has 1024 slots, the rebuild keeps them.
        let mut next = 255;
        while inside.parts(mc).unwrap().index.len() < 1024 || (inside.0.used(mc) as usize) < inside.parts(mc).unwrap().room() {
            table.delete(mc, big(mc, next - 255)).unwrap();
            table.set(mc, big(mc, next), fix(next)).unwrap();
            next += 1;
        }
        table.delete(mc, big(mc, next - 255)).unwrap();
        let index = index_of(mc, table);
        // The work of hashing one key: the new key is hashed once, and then the first key of the rebuild.
        let outer = mc.begin_work(1 << 20);
        table.get(mc, big(mc, next)).unwrap();
        let per_key = mc.end_work(outer);
        let outer = mc.begin_work(2 * per_key + inside.0.used(mc));
        assert!(table.set(mc, big(mc, next), fix(next)).is_err());
        mc.end_work(outer);
        assert_eq!((index_of(mc, table) == index, inside.0.epoch(mc), table.len(mc)), (true, UNLINKED, 254));
        for number in next - 254..next {
            assert_eq!(table.get(mc, big(mc, number)), Ok(Some(fix(number))), "{number}");
        }
        assert_eq!(table.get(mc, big(mc, next)), Ok(None));
        table.set(mc, big(mc, next), fix(next)).unwrap();
        assert_eq!((table.get(mc, big(mc, next)), table.len(mc)), (Ok(Some(fix(next))), 255));
    });
}

/// Returns the word index of `shape`, as a value that refers to it holds it.
fn shape_index<'gc>(mc: &Mutation<'gc>, shape: Shape<'gc>) -> u32 {
    word_index(Value::object(mc, shape.0))
}

#[test]
fn an_inline_place_names_the_shape_of_the_object_that_holds_the_value() {
    let arena = arena();
    arena.mutate(|mc| {
        let (x, y) = (symbol(mc, "x"), symbol(mc, "y"));
        let shape = shape_of(mc, &["x", "y"]);
        let record = shaped(mc, shape, &[Some(1), Some(2)]);
        assert_eq!(record.inline_place(mc, y, 1).unwrap(), Some((shape_index(mc, shape), 1)));
        // Another key, or a position past the values, is no place.
        assert_eq!(record.inline_place(mc, x, 1).unwrap(), None);
        assert_eq!(record.inline_place(mc, y, 2).unwrap(), None);
        // A table that grows its shape key by key reaches the same shape.
        let table = Tables::new(mc).make().unwrap();
        table.set(mc, x, fix(1)).unwrap();
        table.set(mc, y, fix(2)).unwrap();
        let (place, _) = table.find(mc, y).unwrap().unwrap();
        assert_eq!(table.inline_place(mc, y, place.position).unwrap(), Some((shape_index(mc, shape), 1)));
        // A frozen table names its frozen shape, which is the one its shape field holds.
        table.freeze(mc).unwrap();
        let frozen = table.inline_place(mc, y, 1).unwrap().unwrap();
        assert_ne!(frozen.0, shape_index(mc, shape));
        assert_eq!(table.find(mc, y).unwrap().map(|(place, value)| (place.position, value)), Some((1, fix(2))));
    });
}

#[test]
fn an_inline_place_in_a_grown_record_is_that_of_the_table_it_grew_into() {
    let arena = arena();
    arena.mutate(|mc| {
        let (x, z) = (symbol(mc, "x"), symbol(mc, "z"));
        let shape = shape_of(mc, &["x", "y"]);
        let record = shaped(mc, shape, &[Some(1), Some(2)]);
        record.set(mc, z, fix(3)).unwrap();
        let grown = shape_of(mc, &["x", "y", "z"]);
        assert_eq!(record.inline_place(mc, z, 2).unwrap(), Some((shape_index(mc, grown), 2)));
        assert_eq!(record.inline_place(mc, x, 2).unwrap(), None);
        assert_eq!(record.inline_absent(mc, symbol(mc, "w")).unwrap(), Some(shape_index(mc, grown)));
        assert_eq!(record.inline_absent(mc, z).unwrap(), None);
        // A key that is no field name takes the shape away.
        record.set(mc, fix(5), fix(50)).unwrap();
        let (place, _) = record.find(mc, z).unwrap().unwrap();
        assert_eq!(record.inline_place(mc, z, place.position).unwrap(), Some((0, place.position as u32)));
        assert_eq!(record.inline_absent(mc, symbol(mc, "w")).unwrap(), None);
    });
}

#[test]
fn an_inline_place_without_a_shape_is_the_entry_that_has_the_key() {
    let arena = arena();
    arena.mutate(|mc| {
        let (x, y) = (symbol(mc, "x"), symbol(mc, "y"));
        let map = Tables::new(mc).with_room(4).unwrap();
        map.set(mc, fix(5), fix(50)).unwrap();
        map.set(mc, x, fix(1)).unwrap();
        let (place, _) = map.find(mc, x).unwrap().unwrap();
        assert_eq!(map.inline_place(mc, x, place.position).unwrap(), Some((0, place.position as u32)));
        assert_eq!(map.inline_place(mc, y, place.position).unwrap(), None);
        assert_eq!(map.inline_place(mc, x, place.position + 1).unwrap(), None);
        assert_eq!(map.inline_place(mc, x, usize::MAX).unwrap(), None);
        // A removed entry has no key.
        map.delete(mc, x).unwrap();
        assert_eq!(map.inline_place(mc, x, place.position).unwrap(), None);
    });
}

/// Only a shaped table can remember a key as absent, and only a key that no collection replaces unnoticed.
#[test]
fn an_absent_key_is_remembered_only_for_a_shape() {
    let arena = arena();
    arena.mutate(|mc| {
        let (x, y, z) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "z"));
        let shape = shape_of(mc, &["x", "y"]);
        let record = shaped(mc, shape, &[Some(1), Some(2)]);
        assert_eq!(record.inline_absent(mc, z).unwrap(), Some(shape_index(mc, shape)));
        assert_eq!(record.inline_absent(mc, fix(3)).unwrap(), Some(shape_index(mc, shape)));
        // A key that the shape has is not absent.
        assert_eq!(record.inline_absent(mc, x).unwrap(), None);
        // An object other than an interned symbol can die and another can take its word index.
        assert_eq!(record.inline_absent(mc, text(mc, LONG_KEY)).unwrap(), None);
        let unique = Symbols::of_arena(mc).unwrap().unique_str(&Strings::new(mc), "z").unwrap().value(mc);
        assert_eq!(record.inline_absent(mc, unique).unwrap(), None);
        // A table without a shape can gain the key without changing a shape word.
        let map = Tables::new(mc).with_room(4).unwrap();
        map.set(mc, fix(5), fix(50)).unwrap();
        assert_eq!(map.inline_absent(mc, z).unwrap(), None);
        // A table with a shape, even an empty one, qualifies.
        let empty = Tables::new(mc).make().unwrap();
        assert!(empty.inline_absent(mc, y).unwrap().is_some());
    });
}

#[test]
fn the_counts_of_a_table_are_in_its_header() {
    use crate::layout::ObjectLayout;
    // With the header, 64 bytes for a table and 24 for a record without its items.
    assert_eq!((ObjectLayout::of::<objects::Table>().fields, ObjectLayout::of::<objects::TableRecord>().fields), (7, 2));
    let mut arena = arena();
    arena.mutate(|mc| {
        let names: Vec<String> = (0..SHAPE_KEYS).map(|number| format!("key{number}")).collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        let record = shaped(mc, shape_of(mc, &names), &[Some(1); SHAPE_KEYS]);
        for (gone, name) in names.iter().enumerate() {
            assert_eq!(record.len(mc), SHAPE_KEYS - gone);
            assert_eq!(record.delete(mc, symbol(mc, name)), Ok(true));
        }
        assert_eq!((record.len(mc), entries(mc, record).len()), (0, 0));
        let kept = objects::TableEntries::new(mc, 2, Value::BROKEN).unwrap();
        mc.set_root(1, Value::object(mc, kept));
        for frozen in [false, true] {
            let map = Tables::new(mc).with_room(4).unwrap();
            for number in 0..100 {
                map.set(mc, fix(number), fix(number)).unwrap();
            }
            map.delete(mc, fix(7)).unwrap();
            if frozen {
                map.freeze(mc).unwrap();
            }
            kept.items(mc).set(mc, usize::from(frozen), map.value(mc));
        }
    });
    arena.set_evacuate_all(true);
    arena.collect();
    arena.mutate(|mc| {
        let kept = mc.root(1).downcast::<objects::TableEntries>(mc).unwrap();
        for frozen in [false, true] {
            let map = Table::of(kept.items(mc).get(usize::from(frozen))).unwrap();
            assert_eq!((map.len(mc), map.is_frozen(mc)), (99, frozen));
            assert_eq!((map.get(mc, fix(8)), map.get(mc, fix(7))), (Ok(Some(fix(8))), Ok(None)));
        }
    });
}

/// Without a seed that a script cannot know, it could choose integers that all land in one place of the index.
#[test]
fn integer_keys_hash_with_the_seed_of_the_arena() {
    let mut hashes = Vec::new();
    for seed in [1, 2] {
        let arena = Arena::new(1 << 20, 1);
        arena.mutate(|mc| {
            mc.set_root(0, Symbols::with_seed(mc, seed).unwrap().value(mc));
            for key in [fix(5), Value::flonum(mc, 1e300).unwrap()] {
                hashes.push(hash(mc, key).unwrap().hash);
            }
        });
    }
    assert!(hashes[0] != hashes[2] && hashes[1] != hashes[3]);
}

/// Returns the number of index slots in use of `table`, which has no shape.
fn index_slots_used<'gc>(mc: &Mutation<'gc>, table: Table<'gc>) -> usize {
    let Kept::Inside(table) = table.0 else { panic!("a table without a shape") };
    let index = table.parts(mc).unwrap().index;
    let mut used = 0;
    for slot in 0..index.len() {
        used += usize::from(index.get(slot) != 0);
    }
    used
}

#[test]
fn a_key_added_again_takes_the_index_slot_of_a_deleted_one() {
    let arena = arena();
    arena.mutate(|mc| {
        let table = Tables::new(mc).with_room(100).unwrap();
        for number in 0..100 {
            table.set(mc, fix(number), fix(number)).unwrap();
        }
        for round in 0..1_000 {
            assert_eq!(table.delete(mc, fix(70)), Ok(true));
            table.set(mc, fix(70), fix(round)).unwrap();
            assert_eq!(index_slots_used(mc, table), 100, "round {round}");
        }
        assert_eq!((table.len(mc), table.get(mc, fix(70))), (100, Ok(Some(fix(999)))));
        // The key moved to the end.
        assert_eq!(entries(mc, table).last(), Some(&(fix(70), fix(999))));
    });
}

/// Any order of additions and deletions leaves the entries that a plain list of them would have.
#[test]
fn a_table_agrees_with_a_list_through_additions_and_deletions() {
    let arena = arena();
    arena.mutate(|mc| {
        let table = Tables::new(mc).with_room(1).unwrap();
        let mut expected: Vec<(i64, i64)> = Vec::new();
        let mut random = 1_u64;
        for round in 0..20_000 {
            random = random.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            let key = (random >> 33) as i64 % 60;
            let held = expected.iter().position(|(other, _)| *other == key);
            if random >> 63 == 0 {
                assert_eq!(table.delete(mc, fix(key)), Ok(held.is_some()));
                if let Some(held) = held {
                    expected.remove(held);
                }
            } else {
                table.set(mc, fix(key), fix(round)).unwrap();
                match held {
                    Some(held) => expected[held].1 = round,
                    None => expected.push((key, round)),
                }
            }
            assert_eq!(table.get(mc, fix(key)).unwrap().is_some(), random >> 63 == 1);
        }
        let mut found = Vec::new();
        for (key, value) in &expected {
            found.push((fix(*key), fix(*value)));
        }
        assert_eq!(entries(mc, table), found);
    });
}

#[test]
fn growing_moves_every_index_word() {
    let arena = arena();
    arena.mutate(|mc| {
        for delete_at in [None, Some(3), Some(700)] {
            let table = Tables::new(mc).make().unwrap();
            let mut expected = Vec::new();
            for number in 0..1_000i64 {
                let key = match number % 3 {
                    0 => fix(number),
                    1 => text(mc, &format!("the key with number {number}")),
                    // Hashed by its address.
                    _ => Pairs::new(mc).cons(fix(number), Value::NULL).unwrap().value(mc),
                };
                table.set(mc, key, fix(number)).unwrap();
                expected.push((key, fix(number)));
                if delete_at == Some(number) {
                    let (gone, _) = expected.remove(2);
                    assert!(table.delete(mc, gone).unwrap());
                }
            }
            assert_eq!(table.entries(mc).collect::<Vec<_>>(), expected);
            for (key, value) in expected {
                assert_eq!(table.get(mc, key), Ok(Some(value)));
            }
            assert_eq!(table.get(mc, fix(1)), Ok(None));
        }
    });
}

/// The start of a search comes from the upper half of the hash, so that half has to spread every kind of key.
#[test]
fn regular_keys_spread_over_the_index() {
    let arena = arena();
    arena.mutate(|mc| {
        for shift in [0, 1, 3, 8, 16, 24, 31, 32, 33, 40, 48] {
            let mut taken = vec![0u32; 2_048];
            for number in 0..1_024i64 {
                let hash = hash(mc, fix(number << shift)).unwrap().hash >> 32;
                taken[hash as usize & 2_047] += 1;
            }
            let most = taken.iter().max().unwrap();
            assert!(*most <= 16, "{most} of 1,024 multiples of 2^{shift} start at one slot");
        }
    });
}

#[test]
fn a_long_search_costs_work() {
    let arena = arena();
    arena.mutate(|mc| {
        let table = Tables::new(mc).with_room(600).unwrap();
        let Kept::Inside(inside) = table.0 else { panic!("a table without a shape") };
        let mask = inside.parts(mc).unwrap().index.len() as u64 - 1;
        // Keys that all start their search at the same slot.
        let mut keys = Vec::new();
        for number in 0.. {
            if hash(mc, fix(number)).unwrap().hash >> 32 & mask == 0 {
                keys.push(fix(number));
                if keys.len() == 80 {
                    break;
                }
            }
        }
        for key in &keys {
            table.set(mc, *key, *key).unwrap();
        }
        let outer = mc.begin_work(1_000);
        assert_eq!(table.get(mc, keys[0]), Ok(Some(keys[0])));
        assert_eq!(mc.work_left(), 1_000);
        assert_eq!(table.get(mc, keys[79]), Ok(Some(keys[79])));
        assert_eq!(mc.end_work(outer), 9);
        let outer = mc.begin_work(8);
        assert!(table.get(mc, keys[79]).is_err());
        mc.end_work(outer);
    });
}

/// Every kind of table refuses to change a read-only key, and changes the others.
#[test]
fn a_read_only_key_cannot_change() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (id, name, other) = (symbol(mc, "id"), symbol(mc, "name"), symbol(mc, "other"));
        let record = shaped(mc, tables.shape(&[id, name]).unwrap(), &[Some(1), Some(2)]);
        let grown = tables.make().unwrap();
        let grown_record = shaped(mc, tables.shape(&[id]).unwrap(), &[Some(1)]);
        let map = tables.with_room(4).unwrap();
        for table in [grown, map] {
            table.set(mc, id, fix(1)).unwrap();
        }
        for table in [grown, grown_record, map] {
            table.set(mc, name, fix(2)).unwrap();
        }
        for table in [record, grown, grown_record, map] {
            assert_eq!(table.freeze_keys(mc, &[id, other]), Ok(false), "a key that the table lacks");
            assert_eq!(table.is_key_frozen(mc, id), Ok(false));
            assert_eq!(table.freeze_keys(mc, &[id]), Ok(true));
            assert_eq!((table.is_key_frozen(mc, id), table.is_key_frozen(mc, name), table.is_key_frozen(mc, other)), (Ok(true), Ok(false), Ok(false)));
            assert_eq!(table.set(mc, id, fix(5)), Err(TableError::Immutable));
            assert_eq!(table.set_field(mc, id, fix(5)), Err(TableError::Immutable));
            assert_eq!(table.delete(mc, id), Err(TableError::Immutable));
            assert_eq!(table.clear(mc), Err(TableError::Immutable));
            assert!(!table.set_at(mc, id, 0, fix(5)));
            assert!(!table.is_frozen(mc));
            table.set(mc, name, fix(3)).unwrap();
            table.set(mc, other, fix(4)).unwrap();
            assert_eq!(table.delete(mc, name), Ok(true));
            assert_eq!(table.is_key_frozen(mc, id), Ok(true));
            table.set(mc, name, fix(6)).unwrap();
            assert_eq!(table.set(mc, id, fix(5)), Err(TableError::Immutable));
            assert_eq!((table.get(mc, id), table.get(mc, name), table.get(mc, other)), (Ok(Some(fix(1))), Ok(Some(fix(6))), Ok(Some(fix(4)))));
            table.freeze(mc).unwrap();
            assert_eq!((table.is_key_frozen(mc, name), table.set(mc, name, fix(7))), (Ok(true), Err(TableError::Immutable)));
            let copy = table.copy(mc).unwrap();
            assert_eq!((copy.is_frozen(mc), copy.is_key_frozen(mc, id), copy.is_key_frozen(mc, name)), (false, Ok(true), Ok(false)));
        }
    });
}

/// Tables with the same keys and the same read-only ones share a shape, whatever led to it, so one inline cache serves them all.
#[test]
fn tables_with_the_same_read_only_keys_share_a_shape() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (id, name, other) = (symbol(mc, "id"), symbol(mc, "name"), symbol(mc, "other"));
        let plain = tables.shape(&[id, name]).unwrap();
        let (first, second) = (shaped(mc, plain, &[Some(1), Some(2)]), shaped(mc, plain, &[Some(3), Some(4)]));
        first.freeze_keys(mc, &[id]).unwrap();
        second.freeze_keys(mc, &[id]).unwrap();
        let locked = first.shape(mc).unwrap();
        assert_eq!((second.shape(mc), plain.with_locked(mc, 1)), (Some(locked), Ok(locked)));
        assert_ne!(locked, plain);
        // A remembered place of the plain shape never writes the read-only key, and one of the locked shape writes the other key.
        assert!(!first.set_hinted(mc, id, 0, plain.value(mc), fix(9)));
        assert!(first.set_hinted(mc, name, 1, locked.value(mc), fix(9)));
        assert_eq!((first.get(mc, id), first.get(mc, name)), (Ok(Some(fix(1))), Ok(Some(fix(9)))));
        // A new key keeps the read-only ones, and leads to one shape too.
        first.set(mc, other, fix(5)).unwrap();
        second.set(mc, other, fix(5)).unwrap();
        assert_eq!(first.shape(mc), second.shape(mc));
        assert_eq!(first.shape(mc).map(|shape| (shape.len(mc), shape.is_locked(mc, 0), shape.is_locked(mc, 2))), Some((3, true, false)));
        // A meta table and read-only keys go together.
        let third = shaped(mc, plain, &[Some(1), Some(2)]);
        let meta = tables.make().unwrap();
        third.set_meta(mc, Some(meta)).unwrap();
        third.freeze_keys(mc, &[name]).unwrap();
        assert_eq!((third.meta(mc), third.is_key_frozen(mc, name)), (meta.value(mc), Ok(true)));
        third.set_meta(mc, None).unwrap();
        assert_eq!((third.meta(mc), third.shape(mc)), (Value::FALSE, plain.with_locked(mc, 2).ok()));
    });
}

/// Runs the same operations, picked at random, on a table and on a plain list of entries, and compares the two after each one.
#[test]
fn tables_with_read_only_keys_match_a_model() {
    for seed in 0..60_u64 {
        arena().mutate(|mc| {
            let tables = Tables::new(mc);
            let mut state = seed.wrapping_mul(MULTIPLIER) | 1;
            let mut keys = Vec::new();
            for number in 0..90 {
                if number % 3 == 0 && seed % 2 == 0 {
                    keys.push(fix(number));
                } else {
                    keys.push(symbol(mc, &format!("k{number}")));
                }
            }
            // Few keys for half of the runs, so that their tables stay compact or keep their shape.
            let range = if seed % 4 < 2 { 6 } else { 90 };
            let first = tables.shape(&keys[1..3]).unwrap();
            let mut table = if seed % 3 == 0 { shaped(mc, first, &[Some(1), Some(2)]) } else { tables.make().unwrap() };
            let mut model: Vec<(Value<'_>, Value<'_>, bool)> = table.entries(mc).map(|(key, value)| (key, value, false)).collect();
            for step in 0..400 {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                let key = keys[(state >> 20) as usize % range];
                let at = model.iter().position(|entry| entry.0 == key);
                let locked = at.is_some_and(|at| model[at].2);
                match state >> 40 & 31 {
                    0 | 1 => {
                        assert_eq!(table.freeze_keys(mc, &[key]), Ok(at.is_some()));
                        if let Some(at) = at {
                            model[at].2 = true;
                        }
                    }
                    2 => table = table.copy(mc).unwrap(),
                    3 => {
                        let meta = tables.make().unwrap();
                        table.set_meta(mc, Some(meta)).unwrap();
                        assert_eq!(table.meta(mc), meta.value(mc));
                    }
                    4 => {
                        if model.iter().any(|entry| entry.2) {
                            assert_eq!(table.clear(mc), Err(TableError::Immutable));
                        }
                    }
                    5..=15 => {
                        let expected = if locked { Err(TableError::Immutable) } else { Ok(at.is_some()) };
                        assert_eq!(table.delete(mc, key), expected, "seed {seed}, step {step}");
                        if let (Some(at), false) = (at, locked) {
                            model.remove(at);
                        }
                    }
                    _ => {
                        let expected = if locked { Err(TableError::Immutable) } else { Ok(()) };
                        assert_eq!(table.set(mc, key, fix(step)), expected, "seed {seed}, step {step}");
                        match at {
                            Some(at) if !locked => model[at].1 = fix(step),
                            Some(_) => {}
                            None => model.push((key, fix(step), false)),
                        }
                    }
                }
                let held: Vec<(Value<'_>, Value<'_>, bool)> = table.entries(mc).map(|(key, value)| (key, value, table.is_key_frozen(mc, key).unwrap())).collect();
                assert_eq!(held, model, "seed {seed}, step {step}");
                assert_eq!(table.len(mc), model.len());
            }
        });
    }
}

/// A number key, and a deleted key that comes back, move a compact table straight to one without a shape.
#[test]
fn a_compact_table_that_leaves_its_shape_keeps_its_read_only_keys() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (first, id, name) = (symbol(mc, "first"), symbol(mc, "id"), symbol(mc, "name"));
        for added in [fix(7), first] {
            let table = shaped(mc, tables.shape(&[first, id, name]).unwrap(), &[Some(1), Some(2), Some(3)]);
            table.freeze_keys(mc, &[id]).unwrap();
            assert_eq!(table.delete(mc, first), Ok(true));
            table.set(mc, added, fix(4)).unwrap();
            assert_eq!(table.shape(mc), None);
            assert_eq!((table.is_key_frozen(mc, id), table.is_key_frozen(mc, name), table.is_key_frozen(mc, added)), (Ok(true), Ok(false), Ok(false)));
            assert_eq!((table.set(mc, id, fix(9)), table.delete(mc, id)), (Err(TableError::Immutable), Err(TableError::Immutable)));
            assert_eq!(entries(mc, table), [(id, fix(2)), (name, fix(3)), (added, fix(4))]);
        }
    });
}

/// A sealed table takes new values and no new keys. A strict one only says so, and a table can be both, frozen as well, and keep read-only keys.
#[test]
fn a_table_is_sealed_and_strict() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (id, name, other) = (symbol(mc, "id"), symbol(mc, "name"), symbol(mc, "other"));
        let record = shaped(mc, tables.shape(&[id, name]).unwrap(), &[Some(1), Some(2)]);
        let grown = tables.make().unwrap();
        let grown_record = shaped(mc, tables.shape(&[id]).unwrap(), &[Some(1)]);
        let map = tables.with_room(4).unwrap();
        for table in [grown, map] {
            table.set(mc, id, fix(1)).unwrap();
        }
        for table in [grown, grown_record, map] {
            table.set(mc, name, fix(2)).unwrap();
        }
        for table in [record, grown, grown_record, map] {
            table.freeze_keys(mc, &[id]).unwrap();
            table.make_strict(mc).unwrap();
            assert_eq!((table.is_strict(mc), table.is_sealed(mc), table.is_frozen(mc)), (true, false, false));
            table.seal(mc).unwrap();
            table.seal(mc).unwrap();
            assert_eq!((table.is_strict(mc), table.is_sealed(mc), table.is_frozen(mc)), (true, true, false));
            assert_eq!(table.set(mc, name, fix(3)), Ok(()));
            assert_eq!((table.set(mc, id, fix(3)), table.set(mc, other, fix(3)), table.set_field(mc, fix(9), fix(3)).map(drop)), (Err(TableError::Immutable), Err(TableError::Absent), Err(TableError::Absent)));
            assert_eq!((table.delete(mc, name), table.clear(mc)), (Err(TableError::Immutable), Err(TableError::Immutable)));
            assert_eq!(table.inline_absent(mc, other), Ok(None));
            let copy = table.copy(mc).unwrap();
            assert_eq!((copy.is_strict(mc), copy.is_sealed(mc), copy.is_key_frozen(mc, id)), (true, false, Ok(true)));
            copy.set(mc, other, fix(4)).unwrap();
            assert!(copy.is_strict(mc));
            table.freeze(mc).unwrap();
            assert_eq!((table.is_strict(mc), table.is_sealed(mc), table.is_frozen(mc)), (true, true, true));
            assert_eq!(entries(mc, table), [(id, fix(1)), (name, fix(3))]);
        }
    });
}

/// A frozen table can still be sealed and made strict, and stays frozen.
#[test]
fn a_frozen_table_becomes_strict() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let id = symbol(mc, "id");
        let shape = tables.shape(&[id]).unwrap();
        let (record, with_meta) = (shaped(mc, shape, &[Some(1)]), shaped(mc, shape, &[Some(1)]));
        let meta = tables.make().unwrap();
        with_meta.set_meta(mc, Some(meta)).unwrap();
        for table in [record, with_meta] {
            table.freeze(mc).unwrap();
            table.make_strict(mc).unwrap();
            assert_eq!((table.is_strict(mc), table.is_frozen(mc), table.set(mc, id, fix(2))), (true, true, Err(TableError::Immutable)));
        }
        assert_eq!((record.meta(mc), with_meta.meta(mc)), (Value::FALSE, meta.value(mc)));
    });
}

/// Whatever moves a strict table to another form keeps it strict: a new key, a number key, a deleted key that comes back, and `clear`.
#[test]
fn a_strict_table_stays_strict() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (id, name, other) = (symbol(mc, "id"), symbol(mc, "name"), symbol(mc, "other"));
        for grows in [false, true] {
            for change in 0..5 {
                let table = shaped(mc, tables.shape(&[id, name]).unwrap(), &[Some(1), Some(2)]);
                if grows {
                    table.set(mc, other, fix(3)).unwrap();
                }
                table.make_strict(mc).unwrap();
                match change {
                    0 => table.set(mc, symbol(mc, "new"), fix(4)).unwrap(),
                    1 => table.set(mc, fix(7), fix(4)).unwrap(),
                    2 => {
                        table.delete(mc, id).unwrap();
                        table.set(mc, id, fix(4)).unwrap();
                    }
                    3 => table.clear(mc).unwrap(),
                    _ => table.set_meta(mc, Some(tables.make().unwrap())).unwrap(),
                }
                assert!(table.is_strict(mc), "change {change} of a table that has grown: {grows}");
                table.set(mc, name, fix(5)).unwrap();
                assert_eq!((table.get(mc, name), table.is_strict(mc)), (Ok(Some(fix(5))), true));
            }
        }
    });
}

/// Makes a type `name` with `keys`, of which those at the bits of `mutable` can change.
fn make_type<'gc>(mc: &Mutation<'gc>, name: &str, keys: &[Value<'gc>], mutable: u64, meta: Option<Table<'gc>>) -> Shape<'gc> {
    Tables::new(mc).make_type(from_str(&Strings::new(mc), name).unwrap(), keys, mutable, meta).unwrap()
}

#[test]
fn a_typed_table_keeps_its_type() {
    arena().mutate(|mc| {
        let tables = Tables::new(mc);
        let (x, y, other) = (symbol(mc, "x"), symbol(mc, "y"), symbol(mc, "other"));
        let meta = tables.make().unwrap();
        let (point, lookalike) = (make_type(mc, "point", &[x, y], 0b10, Some(meta)), make_type(mc, "point", &[x, y], 0b10, Some(meta)));
        assert!(point != lookalike);
        assert_eq!((point.type_of(mc), Shape::of_type(mc, point.value(mc)), point.len(mc)), (Some(point), Some(point), 2));
        let plain = shaped(mc, tables.shape(&[x, y]).unwrap(), &[Some(1), Some(2)]);
        assert_eq!((plain.type_of(mc), plain.is_of(mc, point), Shape::of_type(mc, plain.shape(mc).unwrap().value(mc))), (None, false, None));
        let made = shaped(mc, point, &[Some(1), Some(2)]);
        let half = shaped(mc, point, &[Some(1), Some(2)]);
        half.freeze_keys(mc, &[y]).unwrap();
        let frozen = shaped(mc, point, &[Some(1), Some(2)]);
        frozen.freeze(mc).unwrap();
        // The shape of a table with read-only keys is a twin of the type, and no type itself.
        let twin = half.shape(mc).unwrap();
        assert_eq!((twin == point, twin.type_of(mc), Shape::of_type(mc, twin.value(mc))), (false, Some(point), None));
        // Each single key, frozen or not, takes a twin, and twins that find no free slot are not shared.
        for table in [made, half, frozen] {
            assert_eq!((table.is_of(mc, point), table.is_of(mc, lookalike), table.type_of(mc)), (true, false, Some(point)));
            assert_eq!((table.is_sealed(mc), table.is_strict(mc), table.meta(mc)), (true, true, meta.value(mc)));
            assert_eq!((table.set(mc, x, fix(5)), table.delete(mc, y), table.clear(mc)), (Err(TableError::Immutable), Err(TableError::Immutable), Err(TableError::Immutable)));
            assert_eq!(table.set_meta(mc, None), Err(TableError::Immutable));
            let copy = table.copy(mc).unwrap();
            assert_eq!((copy.type_of(mc), copy.is_frozen(mc), copy.meta(mc)), (Some(point), false, meta.value(mc)));
            assert_eq!((copy.is_sealed(mc), copy.is_strict(mc), copy.set(mc, other, fix(5))), (true, true, Err(TableError::Absent)));
            assert_eq!(entries(mc, table), [(x, fix(1)), (y, fix(2))]);
        }
        assert_eq!((made.set(mc, y, fix(5)), made.set(mc, other, fix(5))), (Ok(()), Err(TableError::Absent)));
        assert_eq!((half.set(mc, y, fix(5)), frozen.set(mc, y, fix(5))), (Err(TableError::Immutable), Err(TableError::Immutable)));
        assert_eq!((plain.set(mc, other, fix(5)), plain.type_of(mc)), (Ok(()), None));
    });
}

/// The mark is on everything that makes a table of the type: its twins, the variants of an enum, and their twins.
#[test]
fn a_type_of_typed_code_is_marked() {
    arena().mutate(|mc| {
        let (tables, strings, x) = (Tables::new(mc), Strings::new(mc), symbol(mc, "x"));
        let name = from_str(&strings, "name").unwrap();
        let point = tables.make_checked_type(name, &[x], 1, None).unwrap();
        let whole = tables.make_checked_enum(name, None).unwrap();
        let variant = tables.make_variant(whole, name, &[x]).unwrap();
        for kind in [point, variant] {
            for shape in [kind, kind.frozen(mc).unwrap(), kind.with_locked(mc, 1).unwrap(), kind.sealed(mc).unwrap()] {
                assert!(shape.is_checked(mc));
            }
        }
        let plain = tables.make_enum(name, None).unwrap();
        let other = tables.make_variant(plain, name, &[x]).unwrap();
        for shape in [make_type(mc, "point", &[x], 1, None), plain, other, tables.shape(&[x]).unwrap()] {
            assert!(!shape.is_checked(mc));
        }
        assert!(whole.is_checked(mc));
    });
}

#[test]
fn a_table_of_a_variant_is_of_its_enum() {
    arena().mutate(|mc| {
        let (tables, strings) = (Tables::new(mc), Strings::new(mc));
        let (x, y) = (symbol(mc, "x"), symbol(mc, "y"));
        let (first, second) = (tables.make_enum(from_str(&strings, "first").unwrap(), None).unwrap(), tables.make_enum(from_str(&strings, "second").unwrap(), None).unwrap());
        let some = tables.make_variant(first, from_str(&strings, "first:some").unwrap(), &[x, y]).unwrap();
        let none = tables.make_variant(first, from_str(&strings, "first:none").unwrap(), &[]).unwrap();
        let other = make_type(mc, "point", &[x, y], 0, None);
        assert_eq!((first.is_enum(mc), some.is_enum(mc), other.is_enum(mc)), (true, false, false));
        assert_eq!((some.enum_of(mc), none.enum_of(mc), first.enum_of(mc), other.enum_of(mc)), (Some(first), Some(first), None, None));
        assert_eq!((first.takes(mc, 0), none.takes(mc, 0), some.takes(mc, 2), some.takes(mc, 1)), (false, true, true, false));
        assert_eq!((Shape::of_type(mc, first.value(mc)), Shape::of_type(mc, some.value(mc))), (Some(first), Some(some)));
        let made = shaped(mc, some, &[Some(1), Some(2)]);
        let frozen = shaped(mc, some, &[Some(1), Some(2)]);
        frozen.freeze(mc).unwrap();
        for table in [made, frozen, made.copy(mc).unwrap()] {
            assert_eq!((table.type_of(mc), table.is_of(mc, some), table.is_of(mc, first)), (Some(some), true, true));
            assert_eq!((table.is_of(mc, none), table.is_of(mc, second), table.is_of(mc, other)), (false, false, false));
            assert_eq!([first, second, other].map(|kind| kind.variant_index(mc, table.value(mc))), [fix(0), Value::FALSE, Value::FALSE]);
            assert_eq!(table.set(mc, x, fix(5)), Err(TableError::Immutable));
        }
        assert_eq!(first.variant_index(mc, shaped(mc, none, &[]).value(mc)), fix(1));
        assert_eq!((first.variant_count(mc), second.variant_count(mc)), (2, 0));
        // The variants have the meta table of the enum.
        let meta = tables.make().unwrap();
        let marked = tables.make_enum(from_str(&strings, "marked").unwrap(), Some(meta)).unwrap();
        let only = tables.make_variant(marked, from_str(&strings, "marked:only").unwrap(), &[x]).unwrap();
        assert_eq!((shaped(mc, only, &[Some(1)]).meta(mc), shaped(mc, none, &[]).meta(mc)), (meta.value(mc), Value::FALSE));
        let plain = shaped(mc, tables.shape(&[x, y]).unwrap(), &[Some(1), Some(2)]);
        assert_eq!([plain.value(mc), fix(5), some.value(mc)].map(|value| first.variant_index(mc, value)), [Value::FALSE; 3]);
        assert_eq!((plain.is_of(mc, first), shaped(mc, other, &[Some(1), Some(2)]).is_of(mc, first)), (false, false));
    });
}

#[test]
fn a_typed_table_keeps_its_type_when_its_type_has_no_room_for_a_twin() {
    arena().mutate(|mc| {
        let mut keys = Vec::new();
        for name in ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l"] {
            keys.push(symbol(mc, name));
        }
        let kind = make_type(mc, "wide", &keys, u64::MAX, None);
        let mut held = Vec::new();
        for &key in &keys {
            let table = shaped(mc, kind, &[Some(7); 12]);
            table.freeze_keys(mc, &[key]).unwrap();
            assert_eq!((table.type_of(mc), table.is_sealed(mc), table.set(mc, key, fix(1))), (Some(kind), true, Err(TableError::Immutable)));
            assert_eq!(table.copy(mc).unwrap().type_of(mc), Some(kind));
            held.push(table);
        }
        assert!(held.iter().all(|table| table.is_of(mc, kind)));
    });
}

#[test]
fn a_type_that_dies_makes_the_cells_stale() {
    let mut arena = arena();
    let word = arena.mutate(|mc| {
        let x = symbol(mc, "x");
        let made = shaped(mc, make_type(mc, "point", &[x], 0, None), &[Some(1)]);
        mc.set_root(1, made.value(mc));
        let place = made.find(mc, x).unwrap().unwrap().0;
        // The cells may remember the type, so its death must count.
        made.inline_place(mc, x, place.position).unwrap().unwrap().0
    });
    assert!(word != 0);
    let before = arena.hint_changes();
    arena.collect();
    arena.mutate(|mc| assert!(Table::of(mc.root(1)).unwrap().type_of(mc).is_some()));
    let kept = arena.hint_changes();
    arena.mutate(|mc| mc.set_root(1, Value::VOID));
    arena.collect();
    assert!(arena.hint_changes() != kept, "{before} {kept}");
}
