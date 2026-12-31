//! Syntax objects, lexical contexts and source locations, stored in the arena.
//!
//! A syntax span keeps the metadata of its source alive. A [`SyntaxSession`] separately keeps the
//! source bytes alive. Dropping the last clone of the session allows the text to be collected.

use crate::gc::{ForeignRoot, FrozenRef, Gc, Mutation, OutOfMemory, Root, Value};
use crate::objects::{
    self, Data, SessionFields, SyntaxContextFields, SyntaxFields, SyntaxMetaFields, SyntaxOriginFields, SyntaxSourceFields,
    SyntaxTextFields,
};

#[cfg(test)]
#[path = "tests/syntax.rs"]
mod tests;

/// Source bytes, without an encoding requirement.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SyntaxText<'gc>(Gc<'gc, objects::SyntaxText>);

impl<'gc> SyntaxText<'gc> {
    pub fn new(mc: &Mutation<'gc>, bytes: impl AsRef<[u8]>) -> Result<Self, OutOfMemory> {
        let bytes = bytes.as_ref();
        let copy = frozen_slice(mc, bytes.len(), |out| out.copy_from_slice(bytes))?;
        Ok(Self(objects::SyntaxText::new(mc, copy)?))
    }

    pub fn bytes(self, mc: &Mutation<'gc>) -> &'gc [u8] {
        self.0.bytes(mc).map_or(&[], |bytes| bytes)
    }
}

/// Source metadata: a name, the offsets where lines start, and the text while a session keeps it
/// alive. A session keeps the text alive. A span keeps only the metadata alive.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SyntaxSource<'gc>(Gc<'gc, objects::SyntaxSource>);

impl<'gc> SyntaxSource<'gc> {
    /// Returns the source that `value` holds, if it holds one.
    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::SyntaxSource(source)) => Some(Self(source)),
            _ => None,
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        Value::object(mc, self.0)
    }

    pub fn name(self, mc: &Mutation<'gc>) -> Option<SyntaxText<'gc>> {
        self.0.name(mc).map(SyntaxText)
    }

    /// Returns `None` once the text has been collected.
    pub fn text(self, mc: &Mutation<'gc>) -> Option<SyntaxText<'gc>> {
        self.0.text(mc).map(SyntaxText)
    }

    /// Makes the metadata of a source without its text: its `name`, its length `size` and the offsets where its lines start,
    /// as [`SyntaxSource::line_starts`] gives them. `None` unless the offsets start at zero, rise, and stay within `size`.
    pub fn detached(mc: &Mutation<'gc>, name: Option<&[u8]>, size: u32, lines: &[u32]) -> Result<Option<Self>, OutOfMemory> {
        if lines.first() != Some(&0) || lines.windows(2).any(|pair| pair[0] >= pair[1]) || lines.last().is_some_and(|&last| last > size) {
            return Ok(None);
        }
        let name = name.map(|name| SyntaxText::new(mc, name)).transpose()?;
        let lines = frozen_slice(mc, lines.len(), |out| out.copy_from_slice(lines))?;
        Ok(Some(Self(objects::SyntaxSource::new(mc, name.map(|label| label.0), None, u64::from(size), lines)?)))
    }

    #[inline]
    pub fn byte_len(self, mc: &Mutation<'gc>) -> usize {
        self.0.size(mc) as usize
    }

    /// Returns the byte offset of the start of each line. Offsets count from zero.
    pub fn line_starts(self, mc: &Mutation<'gc>) -> &'gc [u32] {
        self.0.lines(mc).map_or(&[], |lines| lines)
    }

    /// Returns the line and column of byte `offset`, or `None` if `offset` is past the end of the source. The offset of the end of the source is valid. This works after the text has been collected.
    pub fn location(self, mc: &Mutation<'gc>, offset: u32) -> Option<SyntaxLocation> {
        if offset as usize > self.byte_len(mc) {
            return None;
        }
        let starts = self.line_starts(mc);
        let line = starts.partition_point(|&start| start <= offset);
        let start = *starts.get(line.checked_sub(1)?)?;
        Some(SyntaxLocation { line: line as u32, column: offset - start + 1 })
    }
}

/// One-based line and column. Columns count bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SyntaxLocation {
    pub line: u32,
    pub column: u32,
}

/// Keeps one source and its text alive across steps. Dropping the last clone allows the text to
/// be collected. Spans that are still alive keep the source metadata alive.
#[derive(Clone)]
pub struct SyntaxSession {
    root: Root<objects::Session>,
}

impl SyntaxSession {
    pub fn new(mc: &Mutation<'_>, bytes: impl AsRef<[u8]>) -> Result<Self, OutOfMemory> {
        Self::create(mc, None, bytes.as_ref())
    }

    pub fn named(mc: &Mutation<'_>, name: &str, bytes: impl AsRef<[u8]>) -> Result<Self, OutOfMemory> {
        Self::create(mc, Some(name), bytes.as_ref())
    }

    fn create(mc: &Mutation<'_>, name: Option<&str>, bytes: &[u8]) -> Result<Self, OutOfMemory> {
        let len = u32::try_from(bytes.len()).map_err(|_| mc.out_of_memory())?;
        let text = SyntaxText::new(mc, bytes)?;
        let name = name.map(|name| SyntaxText::new(mc, name)).transpose()?;
        let lines = frozen_slice(mc, line_starts(bytes).count(), |out| out.iter_mut().zip(line_starts(bytes)).for_each(|(entry, start)| *entry = start))?;
        let source = objects::SyntaxSource::new(mc, name.map(|label| label.0), Some(text.0), u64::from(len), lines)?;
        let session = objects::Session::new(mc, Some(source), Some(text.0))?;
        Ok(Self { root: Root::new(mc, session)? })
    }

    pub fn source<'gc>(&self, mc: &Mutation<'gc>) -> Result<SyntaxSource<'gc>, ForeignRoot> {
        Ok(SyntaxSource(self.root.get(mc)?.source(mc).expect("a session has its source")))
    }

    pub fn text<'gc>(&self, mc: &Mutation<'gc>) -> Result<SyntaxText<'gc>, ForeignRoot> {
        Ok(SyntaxText(self.root.get(mc)?.text(mc).expect("a session has its text")))
    }
}

/// Allocates a frozen slice of `len` default-valued items, which `fill` then initializes. The
/// arena's budget is charged the size of the slice. If the system cannot allocate the slice, this
/// fails as an arena allocation does, instead of aborting.
fn frozen_slice<'gc, T: Copy + Default + 'static>(
    mc: &Mutation<'gc>,
    len: usize,
    fill: impl FnOnce(&mut [T]),
) -> Result<FrozenRef<'gc, Box<[T]>>, OutOfMemory> {
    let mut items = Vec::new();
    items.try_reserve_exact(len).map_err(|_| mc.out_of_memory())?;
    items.resize(len, T::default());
    fill(&mut items);
    mc.frozen_owning(items.into_boxed_slice(), len * size_of::<T>())
}

fn line_starts(bytes: &[u8]) -> impl Iterator<Item = u32> + '_ {
    std::iter::once(0).chain(bytes.iter().enumerate().filter_map(|(i, &byte)| {
        // CRLF is one newline; a lone CR also starts a line.
        if byte == b'\n' || byte == b'\r' && bytes.get(i + 1) != Some(&b'\n') {
            Some((i + 1) as u32)
        } else {
            None
        }
    }))
}

/// A source range `start..end`, measured in bytes. A span keeps the source metadata alive, but
/// not the text. A default span has no source.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SyntaxSpan<'gc> {
    source: Option<SyntaxSource<'gc>>,
    start: u32,
    end: u32,
}

impl<'gc> SyntaxSpan<'gc> {
    /// Returns a span of `source`, or `None` unless `start <= end <= source.byte_len()`.
    #[inline]
    pub fn new(mc: &Mutation<'gc>, source: SyntaxSource<'gc>, start: u32, end: u32) -> Option<Self> {
        if start <= end && end as usize <= source.byte_len(mc) {
            Some(Self { source: Some(source), start, end })
        } else {
            None
        }
    }

    fn of(source: Option<Gc<'gc, objects::SyntaxSource>>, word: u64) -> Self {
        Self { source: source.map(SyntaxSource), start: word as u32, end: (word >> 32) as u32 }
    }

    fn source_gc(self) -> Option<Gc<'gc, objects::SyntaxSource>> {
        self.source.map(|source| source.0)
    }

    fn word(self) -> u64 {
        u64::from(self.start) | u64::from(self.end) << 32
    }

    pub fn source(self) -> Option<SyntaxSource<'gc>> {
        self.source
    }

    pub fn location(self, mc: &Mutation<'gc>) -> Option<SyntaxLocation> {
        self.source?.location(mc, self.start)
    }

    pub fn start(self) -> u32 {
        self.start
    }

    pub fn end(self) -> u32 {
        self.end
    }
}

/// A scope. Two identifiers with the same name are the same identifier only if they have the
/// same scopes. Scopes are compared by identity, so any object can serve as a scope.
/// [`SyntaxScope::new`] creates a scope that is distinct from every other scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SyntaxScope<'gc>(Value<'gc>);

impl<'gc> SyntaxScope<'gc> {
    pub fn new(mc: &Mutation<'gc>) -> Result<Self, OutOfMemory> {
        Ok(Self(Value::object(mc, objects::SyntaxScope::new(mc)?)))
    }

    /// Returns the scope that `value` represents.
    pub fn of(value: Value<'gc>) -> Self {
        Self(value)
    }

    pub fn value(self) -> Value<'gc> {
        self.0
    }
}

/// An identifier's scopes. Each scope appears once.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SyntaxContext<'gc>(Gc<'gc, objects::SyntaxContext>);

impl<'gc> SyntaxContext<'gc> {
    pub fn new(mc: &Mutation<'gc>, scopes: &[SyntaxScope<'gc>]) -> Result<Self, OutOfMemory> {
        let context = objects::SyntaxContext::new(mc, scopes.len(), Value::FALSE)?;
        let items = context.items(mc);
        for (i, scope) in scopes.iter().enumerate() {
            items.set(mc, i, scope.0);
        }
        Ok(Self(context))
    }

    pub fn scopes(self, mc: &Mutation<'gc>) -> impl ExactSizeIterator<Item = SyntaxScope<'gc>> + use<'gc> {
        let items = self.0.items(mc);
        (0..items.len()).map(move |i| SyntaxScope(items.get(i)))
    }
}

/// A source location in an expansion's history. `parent` links to the preceding origin.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SyntaxOrigin<'gc>(Gc<'gc, objects::SyntaxOrigin>);

impl<'gc> SyntaxOrigin<'gc> {
    pub fn new(mc: &Mutation<'gc>, span: SyntaxSpan<'gc>, parent: Option<Self>) -> Result<Self, OutOfMemory> {
        Ok(Self(objects::SyntaxOrigin::new(mc, span.source_gc(), span.word(), parent.map(|origin| origin.0))?))
    }

    pub fn span(self, mc: &Mutation<'gc>) -> SyntaxSpan<'gc> {
        SyntaxSpan::of(self.0.source(mc), self.0.span(mc))
    }

    pub fn parent(self, mc: &Mutation<'gc>) -> Option<Self> {
        self.0.parent(mc).map(Self)
    }
}

/// A reader abbreviation for quoting or unquoting data or syntax. Each variant is named after
/// the form it stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, crate::Named)]
pub enum Abbreviation {
    /// `'`
    #[name("quote")] Quote,
    /// `` ` ``
    #[name("quasiquote")] Quasiquote,
    /// `,`
    #[name("unquote")] Unquote,
    /// `,@`
    #[name("unquote-splicing")] UnquoteSplicing,
    /// `#'`
    #[name("syntax")] Syntax,
    /// `` #` ``
    #[name("quasisyntax")] Quasisyntax,
    /// `#,`
    #[name("unsyntax")] Unsyntax,
    /// `#,@`
    #[name("unsyntax-splicing")] UnsyntaxSplicing,
    /// `{` and `}` around the keys and values of a table. The datum is the list of them: `{a 1}` stands for `(rg/table (a 1))`.
    #[name("rg/table")] Table,
    /// `#~"` and `"` around an interpolated string. The datum is the list of its pieces of text and the data in its holes:
    /// `#~"a {x}"` stands for `(rg/interpolate ("a " x))`.
    #[name("rg/interpolate")] Interpolate,
}

/// The shape of a reader datum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SyntaxKind {
    /// A number, string, boolean, or character.
    Literal,
    /// An interned symbol, resolved in the node's lexical context.
    Identifier,
    /// `()` or pairs whose heads are syntax nodes. A dotted tail is another syntax node;
    /// a proper list ends in `()`.
    List,
    /// An immutable vector of syntax nodes.
    Vector,
    /// The datum is the prefix's operand, wrapped in a syntax node.
    Abbreviation(Abbreviation),
}

impl SyntaxKind {
    /// Returns the number that stands for the kind, as [`SyntaxKind::from_tag`] reads it.
    pub fn tag(self) -> u32 {
        match self {
            Self::Literal => 0,
            Self::Identifier => 1,
            Self::List => 2,
            Self::Vector => 3,
            Self::Abbreviation(Abbreviation::Quote) => 4,
            Self::Abbreviation(Abbreviation::Quasiquote) => 5,
            Self::Abbreviation(Abbreviation::Unquote) => 6,
            Self::Abbreviation(Abbreviation::UnquoteSplicing) => 7,
            Self::Abbreviation(Abbreviation::Syntax) => 8,
            Self::Abbreviation(Abbreviation::Quasisyntax) => 9,
            Self::Abbreviation(Abbreviation::Unsyntax) => 10,
            Self::Abbreviation(Abbreviation::UnsyntaxSplicing) => 11,
            Self::Abbreviation(Abbreviation::Table) => 12,
            Self::Abbreviation(Abbreviation::Interpolate) => 13,
        }
    }

    /// Returns the kind that [`SyntaxKind::tag`] gave `tag`, if any.
    pub fn from_tag(tag: u32) -> Option<Self> {
        Some(match tag {
            0 => Self::Literal,
            1 => Self::Identifier,
            2 => Self::List,
            3 => Self::Vector,
            4 => Self::Abbreviation(Abbreviation::Quote),
            5 => Self::Abbreviation(Abbreviation::Quasiquote),
            6 => Self::Abbreviation(Abbreviation::Unquote),
            7 => Self::Abbreviation(Abbreviation::UnquoteSplicing),
            8 => Self::Abbreviation(Abbreviation::Syntax),
            9 => Self::Abbreviation(Abbreviation::Quasisyntax),
            10 => Self::Abbreviation(Abbreviation::Unsyntax),
            11 => Self::Abbreviation(Abbreviation::UnsyntaxSplicing),
            12 => Self::Abbreviation(Abbreviation::Table),
            13 => Self::Abbreviation(Abbreviation::Interpolate),
            _ => return None,
        })
    }
}

/// Kind, lexical context and expansion origin, shared by syntax nodes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SyntaxMeta<'gc>(Gc<'gc, objects::SyntaxMeta>);

impl<'gc> SyntaxMeta<'gc> {
    pub fn new(
        mc: &Mutation<'gc>,
        kind: SyntaxKind,
        context: Option<SyntaxContext<'gc>>,
        origin: Option<SyntaxOrigin<'gc>>,
    ) -> Result<Self, OutOfMemory> {
        Ok(Self(objects::SyntaxMeta::new(mc, kind.tag(), context.map(|inner| inner.0), origin.map(|inner| inner.0), Value::NULL)?))
    }

    /// Returns this metadata with `properties` in place of its properties.
    fn with_properties(self, mc: &Mutation<'gc>, properties: Value<'gc>) -> Result<Self, OutOfMemory> {
        Ok(Self(objects::SyntaxMeta::new(mc, self.0.kind(mc), self.0.context(mc), self.0.origin(mc), properties)?))
    }

    /// Returns `None` if the stored tag is invalid.
    pub fn kind(self, mc: &Mutation<'gc>) -> Option<SyntaxKind> {
        SyntaxKind::from_tag(self.0.kind(mc))
    }

    pub fn context(self, mc: &Mutation<'gc>) -> Option<SyntaxContext<'gc>> {
        self.0.context(mc).map(SyntaxContext)
    }

    pub fn origin(self, mc: &Mutation<'gc>) -> Option<SyntaxOrigin<'gc>> {
        self.0.origin(mc).map(SyntaxOrigin)
    }
}

/// Makes the items of the syntax objects that [`Syntax::unopened`] made.
pub trait SyntaxItems<'gc> {
    /// Returns the datum of `syntax`: its list or vector of syntax objects.
    fn items_of(&mut self, syntax: Syntax<'gc>) -> Result<Value<'gc>, OutOfMemory>;
}

/// Gets the datum of an unopened syntax object from the [`SyntaxItems`] of the code that is running. See [`Mutation::set_syntax_items`].
pub type OpenSyntax = for<'gc> fn(&Mutation<'gc>, Syntax<'gc>) -> Result<Value<'gc>, OutOfMemory>;

/// A datum and its span. Absent metadata means a literal without context or origin.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Syntax<'gc>(Gc<'gc, objects::Syntax>);

impl<'gc> Syntax<'gc> {
    /// Creates a syntax node. `meta` describes the shape of `datum`. This does not check that they agree.
    #[inline]
    pub fn new(mc: &Mutation<'gc>, datum: Value<'gc>, span: SyntaxSpan<'gc>, meta: Option<SyntaxMeta<'gc>>) -> Result<Self, OutOfMemory> {
        Self::bound(mc, datum, span, meta, None)
    }

    /// Creates a syntax node as [`Syntax::new`] does, and also stores `binding`. For an identifier,
    /// `binding` is a value that represents what the identifier refers to. [`Syntax::binding`] returns it.
    #[inline]
    pub fn bound(
        mc: &Mutation<'gc>,
        datum: Value<'gc>,
        span: SyntaxSpan<'gc>,
        meta: Option<SyntaxMeta<'gc>>,
        binding: Option<Value<'gc>>,
    ) -> Result<Self, OutOfMemory> {
        let binding = binding.unwrap_or(Value::FALSE);
        Ok(Self(objects::Syntax::new(mc, datum, span.source_gc(), span.word(), meta.map(|inner| inner.0), binding)?))
    }

    #[inline]
    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::Syntax(syntax)) => Some(Self(syntax)),
            _ => None,
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        Value::object(mc, self.0)
    }

    pub fn metadata(self, mc: &Mutation<'gc>) -> Option<SyntaxMeta<'gc>> {
        self.0.meta(mc).map(SyntaxMeta)
    }

    /// Returns the binding value passed to [`Syntax::bound`], or `None` if there was none.
    pub fn binding(self, mc: &Mutation<'gc>) -> Option<Value<'gc>> {
        Some(self.0.binding(mc)).filter(|&binding| binding != Value::FALSE)
    }

    /// Returns the list of the properties that were written on this syntax itself, the newest first. Each is `(key)` or `(key datum)`, as a list or the syntax object of one, where
    /// `key` is an identifier.
    pub fn properties(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.metadata(mc).map_or(Value::NULL, |meta| meta.0.properties(mc))
    }

    /// Returns this syntax with `properties` in place of its properties. See [`Syntax::properties`].
    pub fn with_properties(self, mc: &Mutation<'gc>, properties: Value<'gc>) -> Result<Self, OutOfMemory> {
        let meta = match self.metadata(mc) {
            Some(meta) => meta,
            // A literal can have no metadata.
            None => SyntaxMeta::new(mc, SyntaxKind::Literal, None, None)?,
        };
        Self::bound(mc, self.datum(mc), self.span(mc), Some(meta.with_properties(mc, properties)?), self.binding(mc))
    }

    /// Returns `None` if the stored tag is invalid.
    pub fn kind(self, mc: &Mutation<'gc>) -> Option<SyntaxKind> {
        self.metadata(mc).map_or(Some(SyntaxKind::Literal), |meta| meta.kind(mc))
    }

    /// Returns the datum as it is stored. Use [`Syntax::opened`] for the items of a list or vector.
    pub fn datum(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.0.datum(mc)
    }

    /// Creates the syntax object of a list or vector without its items, which [`Syntax::opened`] has made when something looks at them. Most of what a macro gets it only
    /// passes on.
    ///
    /// Only the expansion that makes the object can make its items. So no code may get it that could keep it for longer.
    pub fn unopened(mc: &Mutation<'gc>, span: SyntaxSpan<'gc>, meta: SyntaxMeta<'gc>) -> Result<Self, OutOfMemory> {
        Self::new(mc, Value::BROKEN, span, Some(meta))
    }

    pub fn is_unopened(self, mc: &Mutation<'gc>) -> bool {
        self.datum(mc) == Value::BROKEN
    }

    /// Returns the datum. Makes the items first if they are not made yet, and then keeps them.
    pub fn opened(self, mc: &Mutation<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        if !self.is_unopened(mc) {
            return Ok(self.datum(mc));
        }
        // No code has an unopened object outside of the expansion that made it.
        let open = mc.syntax_items().ok_or(OutOfMemory)?;
        let datum = open(mc, self)?;
        self.set_items(mc, datum);
        Ok(datum)
    }

    /// Stores `datum`, the items of an unopened list or vector.
    pub fn set_items(self, mc: &Mutation<'gc>, datum: Value<'gc>) {
        self.0.set_datum(mc, datum);
    }

    pub fn span(self, mc: &Mutation<'gc>) -> SyntaxSpan<'gc> {
        SyntaxSpan::of(self.0.source(mc), self.0.span(mc))
    }

    pub fn context(self, mc: &Mutation<'gc>) -> Option<SyntaxContext<'gc>> {
        self.metadata(mc)?.context(mc)
    }

    pub fn origin(self, mc: &Mutation<'gc>) -> Option<SyntaxOrigin<'gc>> {
        self.metadata(mc)?.origin(mc)
    }
}
