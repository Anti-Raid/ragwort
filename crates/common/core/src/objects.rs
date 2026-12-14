//! Garbage-collected object types used by the virtual machine. Type identifiers extend the base types in `ragwort-common-types`.

use ragwort_common_types::gc::table::TableHead;
use ragwort_common_types::gc::objects;

objects! {
    /// The objects that every back end uses.
    pub kind Common;

    /// A compiled `syntax-case` pattern descriptor along with the literal identifiers and pattern data it references (see [`crate::syntax_case`]).
    pub struct SyntaxPattern { shape: Frozen<std::boxed::Box<crate::syntax_case::PatternShape>> } items Value
    /// A compiled `syntax` template descriptor and its constituent syntax objects used for macro output expansion.
    pub struct SyntaxTemplate { shape: Frozen<std::boxed::Box<crate::syntax_case::TemplateShape>> } items Value
    /// A mutable heap cell (indirection box) representing a mutated variable shared across multiple capturing closures.
    pub struct Box { value: Value }
    /// A continuation prompt tag used for delimited control. `name` holds the optional name passed to `make-continuation-prompt-tag`, or void.
    pub struct Tag { name: Value }
    /// Language printer constant referenced by interpolated-string bytecode. See [`crate::printer`].
    pub struct Printer { printer: Frozen<&'static crate::printer::PrinterDef> }
    /// An exception condition object: `failure` classifies the error type and names the operation that raised it, while `message` and `irritants` hold the error message and detail values passed to `error`. For a fault raised by the VM, `message` is void and `irritants` holds the values the failed operation was given. `trace` is `#f` until the condition is first raised, and then holds the call trace recorded by `ragwort_bytecode_vm::report`.
    pub struct Condition { failure: Frozen<crate::failure::Failure>, message: Value, irritants: Value, trace: Value }
    /// A runtime module instance. Its items are the top-level variable slots, which the slot instructions access. A slot holds `UNDEFINED` until its variable is defined. `names` is an immutable vector of the variable names, used in diagnostic messages. `interface` is an opaque value defined by the compiler. It describes the module's exports to importing modules.
    pub struct Module {
        name: Value,
        names: Value,
        interface: Frozen<std::boxed::Box<dyn std::any::Any>>,
    } items Value
    /// A procedure accepting keyword arguments (see `ragwort_bytecode_vm::keyword`): wraps a `core` procedure and an optional `plain` procedure, accompanied by sorted lists of accepted `keywords` and `required` keywords.
    pub struct KeywordProcedure { plain: Value, core: Value, keywords: Value, required: Value }
    /// Descriptor for a record structure type (see [`crate::structs`]):
    ///
    /// - `name`: The structure type name (symbol).
    /// - `names`: An immutable vector of field name symbols, ordered supertype fields first.
    /// - `field_flags`: An immutable bytevector containing per-field [`FieldFlags`](crate::structs::FieldFlags) bits.
    /// - `fields`: Total number of fields across this type and its ancestors.
    /// - `flags`: Encoded [`TypeFlags`](crate::structs::TypeFlags) bitfield.
    /// - `variants`: For an enum type, an immutable vector of variant types in declaration order; for a variant type, its fixnum index in that vector; `#f` otherwise.
    /// - `owner`: Declaring module token, or `#f`. Code in that module passes the same token to `dot-ref` to access private fields (see [`crate::structs::Structs::field_named`]).
    /// - Trailing items store the ancestor supertypes, ordered outermost first.
    /// - `checks`: `#f`, or a vector with the predicate of each field that this type declares with one, at the field's index. See [`crate::structs::Structs::field_check`].
    /// - `builtin`: The id of the builtin struct that the type is, or is a subtype of. Zero for any other type. See [`crate::structs::BuiltinStruct`].
    pub struct StructType { name: Value, names: Value, field_flags: Value, fields: u32, flags: u32, variants: Value, owner: Value, checks: Value, meta: Value, builtin: u64 } items Value
    /// An instance of a record structure type: `kind` references its defining [`StructType`] descriptor, and trailing items store its field values.
    pub struct Struct { kind: Member<StructType> } items Value
    /// Weak reference (see `make-weak`). Heap objects are stored weakly in `target` with tag [`HELD`]; immediate values cannot die and are stored directly in `value` with an empty `target`.
    pub struct WeakRef { target: Tagged, value: Value }
    /// Ephemeron table (see `make-ephemeron-table`): a GC-managed identity table whose entries are ephemerons.
    pub struct EphemeronTable { table: Member<TableHead> }
    /// Growable UTF-8 string builder (see `make-string-builder`). Trailing items pack 8 UTF-8 bytes per `u64` (matching flat strings). `written` tracks committed bytes; writes only occur at or after `written`.
    pub struct StringBuilder { written: u64 } items u64
    /// Mutable string buffer (see `make-string-buffer`) pairing a [`StringBuilder`] with its active byte length (`bytes`) and character count (`chars`).
    pub struct StringBuffer { builder: Member<StringBuilder>, bytes: u64, chars: u64 }
}

/// Tag on a [`WeakRef`]'s `target` indicating it originally referenced a heap object. Retained after the object is collected.
pub const HELD: u32 = 1;
