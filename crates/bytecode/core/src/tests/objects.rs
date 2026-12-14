use ragwort_common_types::gc::{Arena, Value};
use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::{Symbol, Symbols};

use ragwort_common_core::objects::{self as common, BoxFields, Common};

use super::{Bytecode, BytecodeFields, Vm};
use crate::{Capture, Op};

#[test]
fn objects_live_beside_the_types_crates() {
    let mut arena = Arena::new(1 << 20, 3);
    arena.mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).unwrap();
        let name = symbols.intern_str(&Strings::new(mc), "x").unwrap();
        let ops = mc.frozen(Box::from([Op::LoadConst { dst: 0, index: 0 }, Op::Return { src: 0 }])).unwrap();
        mc.set_root(0, symbols.value(mc));
        let captures = mc.frozen(Box::<[Capture]>::from([])).unwrap();
        mc.set_root(1, Value::object(mc, Bytecode::new(mc, ops, name.value(mc), captures, 0, None, Value::FALSE, Value::FALSE, 0, Value::FALSE, 0, 0, None, None, None).unwrap()));
        mc.set_root(2, Value::object(mc, common::Box::new(mc, Value::fixnum(7).unwrap()).unwrap()));
    });
    arena.collect();
    arena.mutate(|mc| {
        let code = mc.root(1).downcast::<Bytecode>(mc).unwrap();
        assert_eq!(code.ops(mc).unwrap()[1], Op::Return { src: 0 });
        assert!(Symbol::of(code.constants(mc)).is_some());
        let cell = mc.root(2).downcast::<common::Box>(mc).unwrap();
        cell.set_value(mc, Value::NULL);
        assert_eq!(cell.value(mc), Value::NULL);
        assert!(matches!(Common::of(mc.root(2)), Some(Common::Box(_))));
        assert!(Vm::of(mc.root(2)).is_none());
    });
}
