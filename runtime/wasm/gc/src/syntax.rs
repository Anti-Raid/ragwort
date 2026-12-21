//! Syntax objects as constants of compiled code: scopes, sources, contexts, origins, metadata, syntax nodes, and the patterns
//! and templates of `syntax-case`. The loader makes each from its parts, which it made before. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.

use ragwort_common_core::syntax_case::{PatternShape, SyntaxCase, TemplateShape};
use ragwort_common_types::Wire;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::syntax::{Syntax, SyntaxContext, SyntaxKind, SyntaxMeta, SyntaxOrigin, SyntaxScope, SyntaxSource, SyntaxSpan};
use ragwort_common_types::vector::AnyVector;
use ragwort_common_types::wire::Reader;

use crate::{ERR_INVALID_ARG, ERR_OUT_OF_BOUNDS, ERR_TYPE, SMALL, code, room, with_mutation_u64, with_scratch_u64};

/// The `name_len` of [`make_syntax_source`] for a source without a name.
const NO_NAME: u32 = u32::MAX;

/// Makes a scope, distinct from every other.
pub fn make_syntax_scope() -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        Ok(SyntaxScope::new(mc).map_err(code)?.value())
    })
}

/// Makes the metadata of a source of `size` bytes, without its text. The scratch buffer holds the offsets where its `lines` start,
/// each a little-endian `u32`, then its name of `name_len` bytes, or no name for `u32::MAX`. Fails with `ERR_INVALID_ARG` unless the
/// offsets start at zero, rise, and stay within `size`. It spends a unit of work for each byte.
pub fn make_syntax_source(name_len: u32, size: u32, lines: u32) -> u64 {
    let named = name_len != NO_NAME;
    let Some(len) = lines.checked_mul(4).and_then(|bytes| bytes.checked_add(if named { name_len } else { 0 })) else {
        crate::set_last_error(ERR_OUT_OF_BOUNDS);
        return crate::ERROR_SENTINEL;
    };
    with_scratch_u64(len, move |mc, bytes| {
        room(mc, bytes.len() + SMALL)?;
        mc.spend_work(bytes.len() as u64).map_err(code)?;
        let (starts, name) = bytes.split_at(lines as usize * 4);
        let starts: Vec<u32> = starts.as_chunks::<4>().0.iter().map(|chunk| u32::from_le_bytes(*chunk)).collect();
        let source = SyntaxSource::detached(mc, named.then_some(name), size, &starts).map_err(code)?.ok_or(ERR_INVALID_ARG)?;
        Ok(source.value(mc))
    })
}

/// Makes the context whose scopes are the items of the vector `scopes`. It spends a unit of work for each.
pub fn make_syntax_context(scopes: u64) -> u64 {
    with_mutation_u64(|mc| {
        let scopes = AnyVector::of(Value::from_bits(scopes)).ok_or(ERR_TYPE)?;
        let len = scopes.len(mc);
        room(mc, len.saturating_mul(8) + SMALL)?;
        mc.spend_work(len as u64).map_err(code)?;
        let listed: Vec<SyntaxScope> = (0..len).filter_map(|index| scopes.get(mc, index)).map(SyntaxScope::of).collect();
        Ok(SyntaxContext::new(mc, &listed).map_err(code)?.value(mc))
    })
}

/// Makes the origin of the span `span` of `source` (`start | end << 32`, or `#f` for no source), whose parent is `parent`, or
/// `#f` for none.
pub fn make_syntax_origin(source: u64, span: u64, parent: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let span = span_of(mc, source, span)?;
        let parent = optional(parent, SyntaxOrigin::of)?;
        Ok(SyntaxOrigin::new(mc, span, parent).map_err(code)?.value(mc))
    })
}

/// Makes the metadata of syntax of the kind numbered `kind` (see `SyntaxKind::tag`), with `context` and `origin`, each `#f` for
/// none.
pub fn make_syntax_meta(kind: u32, context: u64, origin: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let kind = SyntaxKind::from_tag(kind).ok_or(ERR_INVALID_ARG)?;
        let context = optional(context, SyntaxContext::of)?;
        let origin = optional(origin, SyntaxOrigin::of)?;
        Ok(SyntaxMeta::new(mc, kind, context, origin).map_err(code)?.value(mc))
    })
}

/// Makes the syntax node of `datum`, with the span `span` of `source` as [`make_syntax_origin`] takes it, the metadata `meta`, and
/// the binding value `binding`, each `#f` for none.
pub fn make_syntax(datum: u64, source: u64, span: u64, meta: u64, binding: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let span = span_of(mc, source, span)?;
        let meta = optional(meta, SyntaxMeta::of)?;
        let binding = Some(Value::from_bits(binding)).filter(|&binding| binding != Value::FALSE);
        Ok(Syntax::bound(mc, Value::from_bits(datum), span, meta, binding).map_err(code)?.value(mc))
    })
}

/// Makes the pattern of `syntax-case` whose shape is the first `shape_len` bytes of the scratch buffer, as `Wire` writes a
/// `PatternShape`, and whose items are those of the vector `items`. Fails with `ERR_INVALID_ARG` if the shape does not read, or an
/// index of it is out of range. It spends a unit of work for each byte and item.
pub fn make_syntax_pattern(shape_len: u32, items: u64) -> u64 {
    with_scratch_u64(shape_len, move |mc, bytes| {
        let (shape, items) = shaped::<PatternShape>(mc, bytes, items)?;
        if !shape.is_well_formed(items.len()) {
            return Err(ERR_INVALID_ARG);
        }
        SyntaxCase(mc).pattern(shape, &items).map_err(code)
    })
}

/// Makes the template of `syntax` as [`make_syntax_pattern`] makes a pattern, from the bytes of a `TemplateShape`.
pub fn make_syntax_template(shape_len: u32, items: u64) -> u64 {
    with_scratch_u64(shape_len, move |mc, bytes| {
        let (shape, items) = shaped::<TemplateShape>(mc, bytes, items)?;
        if !shape.is_well_formed(items.len()) {
            return Err(ERR_INVALID_ARG);
        }
        SyntaxCase(mc).template(shape, &items).map_err(code)
    })
}

/// Reads a shape from all of `bytes`, and the items of the vector `items`, charging for both.
fn shaped<'gc, S: Wire>(mc: &Mutation<'gc>, bytes: &[u8], items: u64) -> Result<(S, Vec<Value<'gc>>), i32> {
    let items = AnyVector::of(Value::from_bits(items)).ok_or(ERR_TYPE)?;
    let len = items.len(mc);
    room(mc, bytes.len().saturating_mul(4).saturating_add(len.saturating_mul(8)) + SMALL)?;
    mc.spend_work((bytes.len() + len) as u64).map_err(code)?;
    let mut reader = Reader::new(bytes, &());
    let shape = S::read(&mut reader).map_err(|_| ERR_INVALID_ARG)?;
    if !reader.is_empty() {
        return Err(ERR_INVALID_ARG);
    }
    Ok((shape, (0..len).filter_map(|index| items.get(mc, index)).collect()))
}

/// Returns the span `span` (`start | end << 32`) of `source`, or the empty span if `source` is `#f`.
fn span_of<'gc>(mc: &Mutation<'gc>, source: u64, span: u64) -> Result<SyntaxSpan<'gc>, i32> {
    let source = Value::from_bits(source);
    if source == Value::FALSE {
        return Ok(SyntaxSpan::default());
    }
    let source = SyntaxSource::of(source).ok_or(ERR_TYPE)?;
    SyntaxSpan::new(mc, source, span as u32, (span >> 32) as u32).ok_or(ERR_INVALID_ARG)
}

/// Returns `None` for `#f`, or what `of` reads from `bits`.
fn optional<'gc, T>(bits: u64, of: impl Fn(Value<'gc>) -> Option<T>) -> Result<Option<T>, i32> {
    let value = Value::from_bits(bits);
    if value == Value::FALSE {
        return Ok(None);
    }
    of(value).map(Some).ok_or(ERR_TYPE)
}
