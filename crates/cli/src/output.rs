//! The `repl` module. It provides `display`, `write` and `newline`, which write to the standard output.
//!
//! The module is written in Scheme, with one operation of the intrinsic group [`Repl`] behind each procedure. See `repl.rg`. A module
//! that the command line loads gets the procedures with `(require repl)`. Input typed at the REPL has them without a `require`.

use std::io::Write;

use ragwort_printer_scheme::{Mode, PrintError, to_string};
use ragwort_types::gc::Value;
use ragwort_vm::{IntrinsicOp, IntrinsicTable, Fault, Group, Groups, HostContext, Operands, Traits};

pub const NAME: &str = "repl";
pub const SOURCE: &str = include_str!("repl.rg");

/// The group of the `repl` module's operations. They write to the standard output, so the compiler keeps every call.
pub struct Repl;

impl Group for Repl {
    const TABLE: &'static IntrinsicTable = &IntrinsicTable {
        name: "repl",
        ops: &[IntrinsicOp::value("display", 1, Traits::empty()), IntrinsicOp::value("write", 1, Traits::empty()), IntrinsicOp::value("newline", 0, Traits::empty())],
    };

    fn call<'gc>(op: u16, cx: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match op {
            DISPLAY => show(cx, args.get(0), Mode::Display),
            WRITE => show(cx, args.get(0), Mode::Write),
            _ => {
                put("\n");
                Ok(Value::VOID)
            }
        }
    }
}

const DISPLAY: u16 = 0;
const WRITE: u16 = 1;

/// The intrinsic groups of the machines that the command line runs.
pub type Intrinsics = ragwort_vm::Standard<ragwort_vm::intrinsics!(Repl)>;

/// The groups of [`Intrinsics`], for code that compiles or loads code for those machines.
pub const GROUPS: Groups = Groups::of::<Intrinsics>();

/// The groups whose operations the `repl` module names.
pub const VISIBLE: &[&IntrinsicTable] = &[Repl::TABLE];

/// The maximum number of bytes that one `display` or `write` writes.
const LIMIT: usize = 1 << 24;

/// Writes `text` to the standard output. A write error, such as a closed pipe, is ignored.
pub fn put(text: &str) {
    let _ = std::io::stdout().lock().write_all(text.as_bytes());
}

/// Flushes the standard output. Text from [`put`] that does not end in a newline can stay buffered until then.
pub fn flush() {
    let _ = std::io::stdout().lock().flush();
}

fn show<'gc>(cx: &mut HostContext<'_, 'gc>, value: Value<'gc>, mode: Mode) -> Result<Value<'gc>, Fault> {
    let text = to_string(cx.mc(), value, mode, LIMIT).map_err(|error| match error {
        PrintError::TooLong => Fault::OutOfRange,
        PrintError::Arena(_) => Fault::OutOfMemory,
    })?;
    cx.charge(text.len() as u64)?;
    put(&text);
    Ok(Value::VOID)
}
