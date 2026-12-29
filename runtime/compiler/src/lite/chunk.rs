//! Splits the functions of a module into chunks, the units that are compiled once some of their functions run often.
//!
//! Tenants that load the same source share machine code only if the Wasm bytes are the same. So the source alone decides what a chunk
//! has: the functions of the module's forms in the order in which the forms are compiled, up to [`CHUNK_OPS`] operations. What a
//! tenant runs decides only which chunks are compiled, and when.

use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::vector::{Vector, Vectors};
use ragwort_wasm_layout::objects::{LiteCode, LiteCodeFields};

use crate::front::CompileError;

/// A form starts a new chunk if the open one would have more operations with it.
const CHUNK_OPS: usize = match option_env!("RAGWORT_CHUNK_OPS") {
    Some(text) => match usize::from_str_radix(text, 10) {
        Ok(ops) => ops,
        Err(_) => 500,
    },
    None => 500,
};

/// The items of a chunk. The first one is the list of its functions, the last one first, without those inside another one. For the second one see
/// [`Chunk::state`].
const FUNCTIONS: usize = 0;
const STATE: usize = 1;

/// A chunk, which each of its functions refers to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Chunk<'gc>(Vector<'gc>);

impl<'gc> Chunk<'gc> {
    /// Returns the chunk of the function `code`, or `None` for one that is never compiled: a top-level form without a loop, code that runs while a program is compiled, and all
    /// code of a load that did not ask for chunks.
    pub fn of(mc: &Mutation<'gc>, code: Gc<'gc, LiteCode>) -> Option<Self> {
        Vector::of(code.chunk(mc)).map(Chunk)
    }

    /// Returns the chunk that [`Chunk::value`] returned as `value`.
    pub fn from_value(value: Value<'gc>) -> Option<Self> {
        Vector::of(value).map(Chunk)
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.0.value(mc)
    }

    /// Returns `#f` for a chunk that runs as bytecode, `#t` for one that is not to be compiled any more, and for a compiled one a closure of its form. The
    /// closure keeps the compiled code alive for as long as something can call one of the functions.
    pub fn state(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.0.items(mc).get(STATE)
    }

    pub fn set_state(self, mc: &Mutation<'gc>, state: Value<'gc>) {
        self.0.items(mc).set(mc, STATE, state);
    }

    /// Returns the functions that are not inside another one, in the order in which they were added.
    pub fn functions(self, mc: &Mutation<'gc>) -> Vec<Gc<'gc, LiteCode>> {
        let mut functions = Vec::new();
        let mut rest = self.0.items(mc).get(FUNCTIONS);
        while let Some(pair) = Pair::of(rest) {
            functions.extend(pair.head(mc).downcast::<LiteCode>(mc));
            rest = pair.tail(mc);
        }
        functions.reverse();
        functions
    }

    pub(super) fn add(self, mc: &Mutation<'gc>, code: Gc<'gc, LiteCode>) -> Result<(), CompileError> {
        let items = self.0.items(mc);
        let functions = Pairs::new(mc).cons(Value::object(mc, code), items.get(FUNCTIONS)).map_err(|_| CompileError::OutOfMemory)?;
        items.set(mc, FUNCTIONS, functions.value(mc));
        Ok(())
    }
}

/// The chunk that gets the functions of the next form.
#[derive(Default)]
pub(super) struct OpenChunk {
    /// Raw bits are safe here for the same reason as in [`OpenModule`](crate::compiler::OpenModule).
    chunk: Option<u64>,
    ops: usize,
}

impl OpenChunk {
    /// Returns the chunk for a form whose functions have `ops` operations.
    pub(super) fn take<'gc>(&mut self, mc: &Mutation<'gc>, ops: usize) -> Result<Chunk<'gc>, CompileError> {
        if let Some(open) = self.chunk.and_then(|bits| Vector::of(Value::from_bits(bits)))
            && self.ops + ops <= CHUNK_OPS
        {
            self.ops += ops;
            return Ok(Chunk(open));
        }
        let made = Vectors::new(mc).from_slice(&[Value::NULL, Value::FALSE]).map_err(|_| CompileError::OutOfMemory)?;
        self.chunk = Some(made.value(mc).to_bits());
        self.ops = ops;
        Ok(Chunk(made))
    }
}
