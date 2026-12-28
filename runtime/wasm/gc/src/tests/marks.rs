use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbols;

use super::{Marks, WasmMarkFields};
use crate::{OK, with_arena_mut};

/// The keys of the test: the first `INHERITED` ones are inherited.
const KEYS: usize = 7;
const INHERITED: usize = 3;

/// Numbers that are the same in every run.
struct Random(u64);

impl Random {
    /// Returns a number below `limit`.
    fn below(&mut self, limit: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % limit
    }
}

/// The marks of each frame, the outermost first, as `(key, value)`.
type Model = Vec<Vec<(usize, i64)>>;

fn nearest(model: &Model, key: usize) -> Option<i64> {
    for frame in model.iter().rev() {
        for (at, value) in frame {
            if *at == key {
                return Some(*value);
            }
        }
    }
    None
}

fn value_of<'gc>(mc: &Mutation<'gc>, marks: Marks<'gc>, key: u64) -> Option<i64> {
    marks.get(mc, Value::from_bits(key)).expect("marks").map(|value| value.as_fixnum().expect("a fixnum"))
}

/// Checks every key of `marks` and of what a new coroutine would inherit from them against `model`.
fn check<'gc>(mc: &Mutation<'gc>, marks: Marks<'gc>, model: &Model, keys: &[u64]) {
    let inherited = marks.inherited(mc).expect("marks");
    assert_eq!(inherited.inherited(mc).expect("marks").value().to_bits(), inherited.value().to_bits());
    let mut set = 0;
    for (index, key) in keys.iter().enumerate() {
        let expected = nearest(model, index);
        assert_eq!(value_of(mc, marks, *key), expected, "key {index}");
        if index < INHERITED {
            assert_eq!(value_of(mc, inherited, *key), expected, "inherited key {index}");
            set += usize::from(expected.is_some());
        } else {
            assert_eq!(value_of(mc, inherited, *key), None, "key {index} is not inherited");
        }
    }
    let mut count = 0;
    let mut at = inherited;
    while let Some(mark) = at.first(mc).expect("marks") {
        count += 1;
        at = Marks(mark.next(mc));
    }
    assert_eq!(count, set, "one mark for each inherited key");
}

#[test]
fn marks_agree_with_a_simple_model_of_frames() {
    assert_eq!(crate::abi::gch_init(8 << 20, 1, 1), OK);
    let mut random = Random(1);
    with_arena_mut((), |rt| {
        rt.arena.mutate(|mc| {
            let strings = Strings::new(mc);
            let symbols = Symbols::of_arena(mc).expect("symbols");
            let name = string::from_str(&strings, "key").expect("room");
            let mut keys = Vec::new();
            for index in 0..KEYS {
                let key = if index < INHERITED {
                    symbols.inherited_key(&strings, name)
                } else {
                    symbols.unique(&strings, name)
                };
                keys.push(key.expect("room").value(mc).to_bits());
            }
            for _ in 0..60 {
                // `unders` has the marks below each frame. The innermost frame of a coroutine starts with inherited marks of its own.
                let mut model: Model = vec![Vec::new()];
                let mut unders = vec![Marks::NONE];
                let mut marks = Marks::NONE;
                for step in 0..60 {
                    match random.below(10) {
                        0..=5 => {
                            let key = random.below(KEYS as u64) as usize;
                            let frame = model.last_mut().expect("a frame");
                            frame.retain(|(at, _)| *at != key);
                            frame.push((key, step));
                            let value = Value::fixnum(step).expect("a fixnum");
                            let under = *unders.last().expect("a frame");
                            marks = marks.set(mc, under, Value::from_bits(keys[key]), value).expect("room");
                        }
                        6 | 7 => {
                            model.push(Vec::new());
                            unders.push(marks);
                        }
                        8 if model.len() > 1 => {
                            model.pop();
                            marks = unders.pop().expect("a frame");
                        }
                        _ => {
                            // A coroutine that is made here goes on in place of the program.
                            let mut own = Vec::new();
                            for key in 0..INHERITED {
                                if let Some(value) = nearest(&model, key) {
                                    own.push((key, value));
                                }
                            }
                            model = vec![own];
                            marks = marks.inherited(mc).expect("marks");
                            unders = vec![Marks::NONE];
                        }
                    }
                    check(mc, marks, &model, &keys);
                }
            }
        });
    });
    crate::abi::gch_reset();
}
