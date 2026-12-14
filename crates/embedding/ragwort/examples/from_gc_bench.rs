//! Counts the cost of `Value::from_gc` for one kind of value. It converts one value two million times:
//!
//! ```text
//! cargo build --release -p ragwort --example from_gc_bench
//! /usr/bin/time -l target/release/examples/from_gc_bench pair
//! ```
//!
//! The kinds are `fixnum`, `float`, `char`, `string`, `pair`, `table`, `symbol`, `vector`, `keyword`, `big`, `bytevector`, `struct`,
//! `external` and `box`. A box is a value that `from_gc` has no kind of its own for. `none` runs the loop without a conversion.

use std::hint::black_box;

use ragwort::Value;
use ragwort_common_types::bytevector::Bytevectors;
use ragwort_common_types::external::{ExternalKind, ExternalRefs};
use ragwort_common_types::gc::{self, Arena, Mutation};
use ragwort_common_types::num::{Ints, Nums};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::table::Tables;
use ragwort_common_types::vector::Vectors;
use ragwort_bytecode_vm::objects;
use ragwort_bytecode_vm::structs::Structs;

/// The number of conversions.
const ROUNDS: usize = 2_000_000;

static ID: ExternalKind<u64> = ExternalKind::by_value("id", |first, second| first == second, |id| *id);

fn fix<'gc>(number: i64) -> gc::Value<'gc> {
    gc::Value::fixnum(number).expect("a small number")
}

/// Makes a value of the kind named `kind`.
fn made<'gc>(mc: &Mutation<'gc>, kind: &str) -> Option<gc::Value<'gc>> {
    let (strings, symbols, pairs) = (Strings::new(mc), Symbols::of_arena(mc).ok()?, Pairs::new(mc));
    let name = symbols.intern_str(&strings, "a-name").ok()?;
    Some(match kind {
        "fixnum" => fix(5),
        "float" => gc::Value::inline_flonum(1.5)?,
        "char" => gc::Value::char('x'),
        "string" => string::from_str(&strings, "a string that is too long for a value word").ok()?.value(),
        "pair" => pairs.cons(fix(1), fix(2)).ok()?.value(mc),
        "table" => Tables::new(mc).make().ok()?.value(mc),
        "symbol" => name.value(mc),
        "vector" => Vectors::new(mc).from_slice(&[fix(1)]).ok()?.value(mc),
        "keyword" => symbols.keyword(mc, name).ok()?.value(mc),
        "big" => {
            let nums = Nums::new(mc);
            Ints(&nums).expt(nums.integer(fix(2))?, 100).ok()?.value()
        }
        "bytevector" => Bytevectors::new(mc).make(4, 0).ok()?.value(mc),
        "struct" => {
            let fields = pairs.list(&[symbols.intern_str(&strings, "x").ok()?.value(mc)]).ok()?;
            let kind = Structs(mc).make_type(name.value(mc), gc::Value::FALSE, fields, pairs.list(&[fix(0)]).ok()?, fix(0), gc::Value::FALSE).ok()?;
            gc::Value::object(mc, Structs(mc).make(kind, [fix(1)].into_iter()).ok()?)
        }
        "external" => ExternalRefs::new(mc).make(&ID, 7, 0, gc::Value::NULL).ok()?.value(mc),
        "box" => gc::Value::object(mc, objects::Box::new(mc, fix(1)).ok()?),
        _ => return None,
    })
}

fn main() {
    let kind = std::env::args().nth(1).unwrap_or_default();
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        if kind == "none" {
            for round in 0..ROUNDS {
                black_box(round);
            }
            return;
        }
        let Some(value) = made(mc, &kind) else {
            eprintln!("usage: from_gc_bench none|fixnum|float|char|string|pair|table|symbol|vector|keyword|big|bytevector|struct|external|box");
            std::process::exit(2);
        };
        for _ in 0..ROUNDS {
            black_box(Value::from_gc(mc, black_box(value)).expect("room for a handle"));
        }
    });
}
