use super::Callable;
use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_vm_core::objects::Task;
use ragwort_vm_core::{CoreIntrinsic, Fault, Fuel, Group, Groups, IntrinsicOp, IntrinsicTable, Traits, ValueFns};

fn core_named(name: &str) -> Option<CoreIntrinsic> {
    CoreIntrinsic::ALL.iter().copied().find(|core| core.name() == name)
}

#[test]
fn the_wasm_copy_resolves_core_names_to_core_intrinsics_and_the_rest_to_its_groups() {
    let callable = Callable::new(ragwort_wasm_intrinsics::STANDARD, &[]).with_standard(ragwort_wasm_intrinsics::TABLES);
    let mut core_ops = 0;
    for (position, table) in ragwort_wasm_intrinsics::TABLES.iter().enumerate() {
        let vm_ops = ragwort_intrinsics::TABLES.get(position).map_or(0, |vm_table| vm_table.ops.len());
        for (index, op) in table.ops.iter().enumerate() {
            // The expander resolves these names to `Prim::Core` before it searches any group, so the compiler never
            // holds a reference to the copy's operation. Each must be one that the copy appended.
            if core_named(op.name).is_some() {
                core_ops += 1;
                assert!(index >= vm_ops, "{} is a core name at index {index} of {}, among the VM's operations", op.name, table.name);
                continue;
            }
            let found = callable.find(op.name).expect("the group is installed").expect("the name is found");
            assert_eq!((usize::from(found.group()), usize::from(found.op())), (position, index), "{}", op.name);
        }
    }
    assert_eq!(core_ops, CoreIntrinsic::ALL.len());
}

#[test]
fn the_vm_groups_stay_the_default() {
    let callable = Callable::default();
    let found = callable.find("string-append").expect("installed").expect("found");
    assert_eq!(found.table().name, ragwort_intrinsics::TABLES[usize::from(found.group())].name);
    assert!(ragwort_intrinsics::TABLES.iter().all(|table| table.ops.iter().all(|op| core_named(op.name).is_none())));
}

fn refuse<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: &[Value<'gc>]) -> Value<'gc> {
    *fault = Fault::Malformed;
    Value::VALUES
}

fn refuse_one<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>) -> Value<'gc> {
    *fault = Fault::Malformed;
    Value::VALUES
}

fn refuse_two<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>, _: Value<'gc>) -> Value<'gc> {
    *fault = Fault::Malformed;
    Value::VALUES
}

fn refuse_three<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>, _: Value<'gc>, _: Value<'gc>) -> Value<'gc> {
    *fault = Fault::Malformed;
    Value::VALUES
}

const FNS: ValueFns = ValueFns { slice: refuse, one: refuse_one, two: refuse_two, three: refuse_three };
static TARGET_OPS: [IntrinsicOp; 1] = [IntrinsicOp::value("target-only", 1, Traits::empty(), FNS)];
static TARGET: IntrinsicTable = IntrinsicTable { name: "target", ops: &TARGET_OPS, structs: &[] };
static TARGET_TABLES: [&IntrinsicTable; 1] = [&TARGET];

/// The standard group of a target that the VM lacks.
struct TargetGroup;

impl Group for TargetGroup {
    const TABLE: &'static IntrinsicTable = &TARGET;
    const NUMBER: u16 = 200;
}

#[test]
fn a_target_s_standard_groups_replace_the_vm_s() {
    let groups = Groups::of::<(TargetGroup, ())>();
    let callable = Callable::new(groups, &[]).with_standard(&TARGET_TABLES);
    let found = callable.find("target-only").expect("installed").expect("found");
    assert_eq!((found.group(), found.op(), found.name()), (0, 0, "target-only"));
    // The VM's groups are not searched, so their names are unknown rather than missing groups.
    assert_eq!(callable.find("string-append"), Ok(None));
    assert_eq!(Callable::new(groups, &[]).find("target-only"), Ok(None));
}
