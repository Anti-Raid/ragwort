//! Character, string, symbol and keyword intrinsics.

use ragwort_common_types::bytevector::AnyBytevector;
use ragwort_common_types::external::ExternalRef;
use ragwort_common_types::gc::{Mutation, ScratchVec, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::string::{self, Str, StrError, Strings};
use ragwort_common_types::symbol::{Keyword, Symbol, Symbols};
use ragwort_common_types::vector::{EveryVector, Vectors};
use ragwort_common_core::HostContext;

use crate::Fuel;
use crate::printer::PrinterDef;
use crate::Fault;


use super::{Operands, Argument, Bounds};
use ragwort_common_core::printer::Printers;
use crate::Intrinsic;

impl TextArea {
    /// Evaluates `string-cursor=?` and `string-cursor-after`.
    #[inline(never)]
    pub(super) fn cursors<'gc>(op: Intrinsic, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        if op == Intrinsic::StringCursorEq {
            let (first, second) = (TextArea::cursor_of(operands.get(0))?, TextArea::cursor_of(operands.get(1))?);
            return Ok(Value::boolean(first == second));
        }
        let (at, text) = TextArea::cursor_of(operands.get(0))?;
        let character = operands.get(1).as_char().ok_or(Fault::WrongType)?;
        Value::cursor(at + character.len_utf8(), text).ok_or(Fault::OutOfRange)
    }
}

impl TextArea {
    /// Verifies that all elements in `xs` are characters and evaluates whether relational operator
    /// `op` holds pairwise across consecutive character elements.
    /// Returns the byte offset that the cursor `value` holds and the hash of the text that it was made for, or [`Fault::WrongType`] if `value` is not a string cursor.
    fn cursor_of(value: Value<'_>) -> Result<(usize, u32), Fault> {
        value.as_cursor().ok_or(Fault::WrongType)
    }

    /// Returns the cursor at byte offset `at` of `string`. The cursor holds the hash of the string's text. A string keeps its hash, so the text is read at most once for it.
    fn cursor_at<'gc>(strings: &Strings<'_, 'gc>, string: Str<'gc>, at: usize) -> Result<Value<'gc>, Fault> {
        Value::cursor(at, strings.hash(string)?).ok_or(Fault::OutOfRange)
    }

    /// Returns the byte offset that the cursor `value` holds, after checking that the cursor was made for the text of `string`.
    /// A cursor of a string with other characters is refused with [`Fault::OutOfRange`], wherever it points.
    pub(super) fn cursor_in<'gc>(strings: &Strings<'_, 'gc>, string: Str<'gc>, value: Value<'gc>) -> Result<usize, Fault> {
        let (at, text) = TextArea::cursor_of(value)?;
        if text != strings.hash(string)? {
            return Err(Fault::OutOfRange);
        }
        Ok(at)
    }

    /// Returns the byte offset in `string` of the position `value`, which is a character index or a string cursor.
    /// A cursor must be one that was made for the text of `string`. For an index, the characters before it are counted.
    pub(super) fn offset<'gc>(strings: &Strings<'_, 'gc>, string: Str<'gc>, value: Value<'gc>) -> Result<usize, Fault> {
        if value.as_cursor().is_none() {
            return Ok(string::byte_offset_of(strings, string, value.as_index()?)?);
        }
        let at = TextArea::cursor_in(strings, string, value)?;
        if !string::is_boundary(strings, string, at) {
            return Err(Fault::OutOfRange);
        }
        Ok(at)
    }
}

/// The relation that a comparison of characters or strings tests.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Order {
    Eq,
    Lt,
    Gt,
    Le,
    Ge,
}

impl Order {
    /// Returns whether `ordering` satisfies the relation.
    fn holds(self, ordering: std::cmp::Ordering) -> bool {
        match self {
            Order::Eq => ordering.is_eq(),
            Order::Lt => ordering.is_lt(),
            Order::Gt => ordering.is_gt(),
            Order::Le => ordering.is_le(),
            Order::Ge => ordering.is_ge(),
        }
    }
}

impl TextArea {
    /// Returns whether `order` holds between each pair of consecutive characters in `xs`. With `folded`, the characters are
    /// compared after case folding.
    pub(super) fn compare_chars<'gc>(order: Order, folded: bool, xs: impl Iterator<Item = Value<'gc>>) -> Result<bool, Fault> {
        let mut before: Option<char> = None;
        let mut so_far = true;
        for value in xs {
            let character = value.as_char().ok_or(Fault::WrongType)?;
            let character = if folded {
                string::foldcase_char(character)
            } else {
                character
            };
            if let Some(previous) = before {
                so_far &= order.holds(previous.cmp(&character));
            }
            before = Some(character);
        }
        Ok(so_far)
    }

    /// Returns whether the `width` characters of `string` from `offset` equal `sep`.
    #[inline(always)]
    fn matches_at<'gc>(strings: &Strings<'_, 'gc>, string: Str<'gc>, sep: Str<'gc>, width: usize, offset: usize) -> Result<bool, Fault> {
        Ok(string::equal(strings, string::substring(strings, string, offset, offset + width)?, sep)?)
    }

    // Deducts VM fuel proportional to the string's character length for a full traversal.
    #[inline(always)]
    fn spend_chars<'gc>(fuel: &mut Fuel, strings: &Strings<'_, 'gc>, string: Str<'gc>) -> Result<(), Fault> {
        fuel.spend_work(strings.mutation(), string::len(strings, string) as u64)
    }

    /// Strips occurrences of `sep` (or whitespace if `sep` is `None`) from the start (`left`) and/or
    /// end (`right`) of string `string`, removing either a single instance or repeated contiguous
    /// instances if `repeat` is true.
    fn trimmed<'gc>(strings: &Strings<'_, 'gc>, string: Str<'gc>, sep: Option<Str<'gc>>, left: bool, right: bool, repeat: bool) -> Result<Str<'gc>, Fault> {
        let Some(sep) = sep else {
            return Ok(match (left, right) {
                (true, true) => string::trim(strings, string)?,
                (true, false) => string::trim_start(strings, string)?,
                (false, true) => string::trim_end(strings, string)?,
                (false, false) => string,
            });
        };
        let (len, width) = (string::len(strings, string), string::len(strings, sep));
        if width == 0 {
            return Ok(string);
        }
        let (mut start, mut end) = (0, len);
        while left && start + width <= end && TextArea::matches_at(strings, string, sep, width, start)? {
            start += width;
            if !repeat {
                break;
            }
        }
        while right && end >= start + width && TextArea::matches_at(strings, string, sep, width, end - width)? {
            end -= width;
            if !repeat {
                break;
            }
        }
        let trimmed = if (start, end) == (0, len) {
            string
        } else {
            string::substring(strings, string, start, end)?
        };
        Ok(trimmed)
    }

    /// Implements Racket-compatible `(string-split string [sep] #:trim? trim #:repeat? repeat)`, splitting
    /// `string` by `sep` (or runs of whitespace if `sep` is `None`), with optional boundary trimming and
    /// collapsing of consecutive delimiters.
    fn string_split<'gc>(mc: &Mutation<'gc>, string: Str<'gc>, sep: Option<Str<'gc>>, trim: bool, repeat: bool) -> Result<Value<'gc>, Fault> {
        let strings = Strings::new(mc);
        let mut pieces = ScratchVec::new(mc);
        match sep {
            None if trim => {
                for piece in string::split_whitespace(&strings, string) {
                    pieces.push(piece?.value())?;
                }
            }
            // When trimming is disabled, boundary whitespace produces an empty string segment at
            // the beginning or end of the output.
            None => {
                let (mut start, mut space) = (0, false);
                for (i, character) in string::chars(&strings, string).enumerate() {
                    if character.is_whitespace() && !space {
                        pieces.push(string::substring(&strings, string, start, i)?.value())?;
                    } else if !character.is_whitespace() && space {
                        start = i;
                    }
                    space = character.is_whitespace();
                }
                let len = string::len(&strings, string);
                let piece_start = if space {
                    len
                } else {
                    start
                };
                pieces.push(string::substring(&strings, string, piece_start, len)?.value())?;
            }
            Some(sep) => {
                let string = if trim {
                    TextArea::trimmed(&strings, string, Some(sep), true, true, repeat)?
                } else {
                    string
                };
                if trim && string::len(&strings, string) == 0 {
                    return Ok(Value::NULL);
                }
                let all = string::split(&strings, string, sep).collect::<Result<Vec<_>, _>>()?;
                let last = all.len().saturating_sub(1);
                // Consecutive delimiter occurrences are treated as a single boundary when
                // collapsing is enabled, suppressing intermediate empty strings.
                for (i, piece) in all.into_iter().enumerate() {
                    if !repeat || i == 0 || i == last || string::len(&strings, piece) > 0 {
                        pieces.push(piece.value())?;
                    }
                }
            }
        }
        Ok(Pairs::new(mc).list(&pieces)?)
    }

    /// Returns string `string` with occurrences of `from` replaced by `to` (replacing all matches if
    /// `all` is true, or only the first match otherwise). An empty `from` pattern matches before each
    /// character and after the final character.
    fn string_replace<'gc>(mc: &Mutation<'gc>, string: Str<'gc>, from: Str<'gc>, to: Str<'gc>, all: bool) -> Result<Value<'gc>, Fault> {
        let strings = Strings::new(mc);
        let (len, width) = (string::len(&strings, string), string::len(&strings, from));
        let mut parts = ScratchVec::new(mc);
        if width == 0 {
            parts.push(to)?;
            if !all {
                parts.push(string)?;
            } else {
                for i in 0..len {
                    parts.push(string::substring(&strings, string, i, i + 1)?)?;
                    parts.push(to)?;
                }
            }
        } else {
            let mut at = 0;
            while let Some(found) = string::find(&strings, string, from, at)? {
                parts.push(string::substring(&strings, string, at, found)?)?;
                parts.push(to)?;
                at = found + width;
                if !all {
                    break;
                }
            }
            if parts.is_empty() {
                return Ok(string.value());
            }
            parts.push(string::substring(&strings, string, at, len)?)?;
        }
        Ok(string::concat_all(&strings, &parts)?.value())
    }

    /// Implements `(string-join strs [sep])`, concatenating the strings in proper list `strs`
    /// separated by delimiter `sep` (defaulting to a single space `" "`).
    pub(super) fn string_join<'gc>(mc: &Mutation<'gc>, strs: Value<'gc>, sep: Option<Value<'gc>>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let (strings, pairs) = (Strings::new(mc), Pairs::new(mc));
        let sep = match sep {
            Some(value) => strings.string(value).ok_or(Fault::WrongType)?,
            None => string::from_str(&strings, " ")?,
        };
        let count = pairs.list_len(strs).ok_or(Fault::WrongType)?;
        if count == 0 {
            return Ok(string::empty(&strings)?.value());
        }
        fuel.spend_work(mc, count)?;
        let mut items = pairs.elements(strs).map(|value| strings.string(value).ok_or(Fault::WrongType));
        // Small joins consisting of up to four strings use a stack-allocated buffer to avoid
        // heap allocation overhead.
        let joined = if count <= 4 {
            let mut parts = [sep; 7];
            for (i, item) in items.enumerate() {
                parts[2 * i] = item?;
            }
            string::concat_all(&strings, &parts[..2 * count as usize - 1])?
        } else {
            let mut parts = ScratchVec::new(mc);
            parts.push(items.next().ok_or(Fault::WrongType)??)?;
            for item in items {
                parts.push(sep)?;
                parts.push(item?)?;
            }
            string::concat_all(&strings, &parts)?
        };
        Ok(fuel.made(mc, joined.value()))
    }

    /// Evaluates whether relation `order` holds pairwise across consecutive strings in
    /// `xs`. With `folded`, the strings are compared after case folding. Prior to each string comparison, VM fuel is deducted proportional to the length of the
    /// shorter string.
    pub(super) fn compare_strings<'gc>(mc: &Mutation<'gc>, order: Order, folded: bool, xs: impl Iterator<Item = Value<'gc>>, fuel: &mut Fuel) -> Result<bool, Fault> {
        let strings = Strings::new(mc);
        let (mut before, mut so_far) = (None, true);
        for value in xs {
            let string = strings.string(value).ok_or(Fault::WrongType)?;
            if let Some(previous) = before
                && so_far
            {
                fuel.spend_work(mc, string::len(&strings, previous).min(string::len(&strings, string)) as u64)?;
                so_far = if folded {
                    order.holds(string::compare_ci(&strings, previous, string)?)
                } else if order == Order::Eq {
                    string::equal(&strings, previous, string)?
                } else {
                    order.holds(string::compare(&strings, previous, string)?)
                };
            }
            before = Some(string);
        }
        Ok(so_far)
    }

    /// Joins `parts` into one string. A part that is not a string is written as text by the printer that `printer` holds, or by the arena's
    /// printer if `printer` is `#f`. See [`crate::printer`].
    pub(super) fn string_interpolate<'gc>(mc: &Mutation<'gc>, printer: Value<'gc>, parts: impl ExactSizeIterator<Item = Value<'gc>>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let printer = if printer.is_false() {
            Printers(mc).of_arena()
        } else {
            Some(Printers(mc).of(printer).ok_or(Fault::WrongType)?)
        };
        let strings = Strings::new(mc);
        fuel.spend_work(mc, parts.len() as u64)?;
        let mut joined = ScratchVec::new(mc);
        let mut text = String::new();
        for part in parts {
            let piece = match strings.string(part) {
                Some(piece) => piece,
                None => {
                    let printer = printer.ok_or(Fault::WrongType)?;
                    text.clear();
                    TextArea::print_part(mc, printer, part, fuel, &mut text)?;
                    string::from_str(&strings, &text)?
                }
            };
            joined.push(piece)?;
        }
        Ok(fuel.made(mc, string::concat_all(&strings, &joined)?.value()))
    }

    /// Appends `part` to `text` as `printer` writes it, and charges fuel for the bytes. The text is limited to the longest string, the room
    /// left in the arena's budget, and what the fuel pays for. If it grows past that, the error says which limit it hit.
    fn print_part<'gc>(mc: &Mutation<'gc>, printer: &PrinterDef, part: Value<'gc>, fuel: &mut Fuel, text: &mut String) -> Result<(), Fault> {
        let room = mc.limit().saturating_sub(mc.used());
        let paid = usize::try_from(fuel.bytes_left()).unwrap_or(usize::MAX);
        let limit = string::FLAT_MAX.min(room).min(paid);
        let printed = (printer.display)(mc, part, limit, fuel, text);
        fuel.spend_bytes(mc, text.len())?;
        match printed {
            Err(Fault::Str(StrError::TooLong)) if limit == paid => Err(Fault::OutOfFuel),
            Err(Fault::Str(StrError::TooLong)) if limit == room => Err(Fault::OutOfMemory),
            printed => printed,
        }
    }

    pub(super) fn string_append<'gc>(mc: &Mutation<'gc>, args: impl ExactSizeIterator<Item = Value<'gc>>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let strings = Strings::new(mc);
        let count = args.len();
        fuel.spend_work(mc, count as u64)?;
        let mut args = args.map(|value| strings.string(value).ok_or(Fault::WrongType));
        let Some(first) = args.next().transpose()? else { return Ok(string::empty(&strings)?.value()) };
        // Common string concatenations with up to eight arguments use a stack-allocated array
        // to avoid heap allocation overhead.
        let joined = if count <= 8 {
            let mut parts = [first; 8];
            for (part, arg) in parts[1..].iter_mut().zip(args) {
                *part = arg?;
            }
            string::concat_all(&strings, &parts[..count])?
        } else {
            let mut parts = ScratchVec::new(mc);
            parts.push(first)?;
            for arg in args {
                parts.push(arg?)?;
            }
            string::concat_all(&strings, &parts)?
        };
        Ok(fuel.made(mc, joined.value()))
    }
}

/// Runs the operations of the area `text`.
pub(crate) struct TextArea;

impl TextArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc>(op: Intrinsic, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match op {
            Intrinsic::CharCiEq | Intrinsic::CharCiGe | Intrinsic::CharCiGt | Intrinsic::CharCiLe | Intrinsic::CharCiLt | Intrinsic::CharDowncase | Intrinsic::CharFoldcase | Intrinsic::CharUpcase | Intrinsic::DigitValue | Intrinsic::IsCharAlphabetic | Intrinsic::IsCharLowerCase | Intrinsic::IsCharNumeric | Intrinsic::IsCharUpperCase | Intrinsic::IsCharWhitespace | Intrinsic::IsStringContains | Intrinsic::IsStringPrefix | Intrinsic::IsStringSuffix | Intrinsic::ListToString | Intrinsic::MakeString | Intrinsic::StringByteLength | Intrinsic::StringByteRef | Intrinsic::StringCiEq | Intrinsic::StringCiGe | Intrinsic::StringCiGt | Intrinsic::StringCiLe | Intrinsic::StringCiLt | Intrinsic::StringCursorLt | Intrinsic::StringCursorOffset | Intrinsic::StringCursorPrev | Intrinsic::StringCursorToIndex | Intrinsic::StringDowncase | Intrinsic::StringFind | Intrinsic::StringFindCursor | Intrinsic::StringFindLast | Intrinsic::StringFindLastCursor | Intrinsic::StringFoldcase | Intrinsic::StringIndexToCursor | Intrinsic::StringOffsetToCursor | Intrinsic::StringReplace | Intrinsic::StringSplit | Intrinsic::StringToUtf8 | Intrinsic::StringToVector | Intrinsic::StringTrim | Intrinsic::StringUpcase | Intrinsic::Utf8ToString | Intrinsic::VectorToString => Self::run_text(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::ExternalKind | Intrinsic::KeywordToString | Intrinsic::StringToKeyword | Intrinsic::StringToSymbol | Intrinsic::SymbolToString | Intrinsic::Gensym | Intrinsic::StringToUninternedSymbol | Intrinsic::IsSymbolInterned => Self::run_names(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::StringCursorEnd | Intrinsic::StringCursorNext | Intrinsic::StringCursorStart | Intrinsic::StringRef => Self::run_cursors(op, cx.mc, operands),
            Intrinsic::StringLength | Intrinsic::StringAppend | Intrinsic::Substring | Intrinsic::StringToList | Intrinsic::StringEq | Intrinsic::StringLt | Intrinsic::StringGt | Intrinsic::StringLe | Intrinsic::StringGe | Intrinsic::StringJoin | Intrinsic::CharToInteger | Intrinsic::IntegerToChar => Self::run_root(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::IsKeyword | Intrinsic::IsSymbol | Intrinsic::IsString | Intrinsic::StringInterpolate | Intrinsic::IsChar | Intrinsic::IsStringCursor | Intrinsic::CharEq | Intrinsic::CharLt | Intrinsic::CharGt | Intrinsic::CharLe | Intrinsic::CharGe => Self::run_root(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::StringCursorEq | Intrinsic::StringCursorAfter => Self::cursors(op, operands),
            _ => Err(Fault::Malformed),
        }
    }

    /// Evaluates `string-ref` and the intrinsics that a loop over a string with cursors calls on each step.
    #[inline(always)]
    fn run_cursors<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        let strings = Strings::new(mc);
        let string = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
        match op {
            Intrinsic::StringRef => {
                let position = operands.get(1);
                let character = if position.as_cursor().is_some() {
                    string::char_at_byte(&strings, string, TextArea::cursor_in(&strings, string, position)?)?.0
                } else {
                    string::char_at(&strings, string, position.as_index()?)?
                };
                Ok(Value::char(character))
            }
            Intrinsic::StringCursorStart => TextArea::cursor_at(&strings, string, 0),
            Intrinsic::StringCursorEnd => TextArea::cursor_at(&strings, string, string::byte_len(&strings, string)),
            Intrinsic::StringCursorNext => {
                let at = TextArea::cursor_in(&strings, string, operands.get(1))?;
                // The new cursor is for the same text, so it carries the same hash.
                let (_, text) = TextArea::cursor_of(operands.get(1))?;
                Value::cursor(at + string::char_at_byte(&strings, string, at)?.1, text).ok_or(Fault::OutOfRange)
            }
            _ => Err(Fault::Malformed),
        }
    }

    /// Evaluates advanced character and string manipulation intrinsics on `operands`.
    #[inline(always)]
    fn run_text<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let strings = Strings::new(mc);
        let made_of = match op {
            Intrinsic::IsCharAlphabetic => return Ok(Value::boolean(operands.get(0).as_character()?.is_alphabetic())),
            Intrinsic::IsCharNumeric => return Ok(Value::boolean(string::digit_value(operands.get(0).as_character()?).is_some())),
            Intrinsic::IsCharWhitespace => return Ok(Value::boolean(operands.get(0).as_character()?.is_whitespace())),
            Intrinsic::IsCharUpperCase => return Ok(Value::boolean(operands.get(0).as_character()?.is_uppercase())),
            Intrinsic::IsCharLowerCase => return Ok(Value::boolean(operands.get(0).as_character()?.is_lowercase())),
            Intrinsic::DigitValue => return Ok(string::digit_value(operands.get(0).as_character()?).map_or(Value::FALSE, |digit| Value::small_fixnum(i64::from(digit)))),
            Intrinsic::CharUpcase => return Ok(Value::char(string::upcase_char(operands.get(0).as_character()?))),
            Intrinsic::CharDowncase => return Ok(Value::char(string::downcase_char(operands.get(0).as_character()?))),
            Intrinsic::CharFoldcase => return Ok(Value::char(string::foldcase_char(operands.get(0).as_character()?))),
            Intrinsic::CharCiEq | Intrinsic::CharCiLt | Intrinsic::CharCiGt | Intrinsic::CharCiLe | Intrinsic::CharCiGe if operands.count() == 0 => return Err(Fault::Arity),
            Intrinsic::CharCiEq => return Ok(Value::boolean(TextArea::compare_chars(Order::Eq, true, operands.from(0))?)),
            Intrinsic::CharCiLt => return Ok(Value::boolean(TextArea::compare_chars(Order::Lt, true, operands.from(0))?)),
            Intrinsic::CharCiGt => return Ok(Value::boolean(TextArea::compare_chars(Order::Gt, true, operands.from(0))?)),
            Intrinsic::CharCiLe => return Ok(Value::boolean(TextArea::compare_chars(Order::Le, true, operands.from(0))?)),
            Intrinsic::CharCiGe => return Ok(Value::boolean(TextArea::compare_chars(Order::Ge, true, operands.from(0))?)),
            Intrinsic::StringCiEq | Intrinsic::StringCiLt | Intrinsic::StringCiGt | Intrinsic::StringCiLe | Intrinsic::StringCiGe if operands.count() == 0 => {
                return Err(Fault::Arity);
            }
            Intrinsic::StringCiEq => return Ok(Value::boolean(TextArea::compare_strings(mc, Order::Eq, true, operands.from(0), fuel)?)),
            Intrinsic::StringCiLt => return Ok(Value::boolean(TextArea::compare_strings(mc, Order::Lt, true, operands.from(0), fuel)?)),
            Intrinsic::StringCiGt => return Ok(Value::boolean(TextArea::compare_strings(mc, Order::Gt, true, operands.from(0), fuel)?)),
            Intrinsic::StringCiLe => return Ok(Value::boolean(TextArea::compare_strings(mc, Order::Le, true, operands.from(0), fuel)?)),
            Intrinsic::StringCiGe => return Ok(Value::boolean(TextArea::compare_strings(mc, Order::Ge, true, operands.from(0), fuel)?)),
            Intrinsic::MakeString if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            Intrinsic::MakeString => {
                let len = operands.get(0).as_index()?;
                let fill = if operands.count() == 2 {
                    operands.get(1).as_character()?
                } else {
                    ' '
                };
                Fault::check_room(mc, ragwort_common_types::string::Strings::room(len.saturating_mul(fill.len_utf8())))?;
                fuel.spend_work(mc, len as u64)?;
                string::repeat(&strings, fill, len)?.value()
            }
            Intrinsic::ListToString => {
                let pairs = Pairs::new(mc);
                let len = pairs.list_len(operands.get(0)).ok_or(Fault::WrongType)?;
                // A character takes up to four bytes, in the scratch vector and in the string.
                Fault::check_room(mc, ragwort_common_types::string::Strings::room(usize::try_from(len).unwrap_or(usize::MAX).saturating_mul(8)))?;
                fuel.spend_work(mc, len)?;
                let mut chars = ScratchVec::new(mc);
                for item in pairs.elements(operands.get(0)) {
                    chars.push(item.as_character()?)?;
                }
                string::from_chars(&strings, chars.iter().copied())?.value()
            }
            Intrinsic::StringUpcase | Intrinsic::StringDowncase | Intrinsic::StringFoldcase => {
                let string = operands.get(0).as_string(&strings)?;
                Fault::check_room(mc, ragwort_common_types::string::Strings::room(string::byte_len(&strings, string)))?;
                TextArea::spend_chars(fuel, &strings, string)?;
                let mapped = match op {
                    Intrinsic::StringUpcase => string::upcase(&strings, string)?,
                    Intrinsic::StringDowncase => string::downcase(&strings, string)?,
                    _ => string::foldcase(&strings, string)?,
                };
                mapped.value()
            }
            Intrinsic::StringToVector | Intrinsic::VectorToString | Intrinsic::StringToUtf8 | Intrinsic::Utf8ToString if !(1..=3).contains(&operands.count()) => {
                return Err(Fault::Arity);
            }
            Intrinsic::StringToUtf8 => {
                let string = operands.get(0).as_string(&strings)?;
                let (start, end) = operands.range(string::len(&strings, string))?;
                // A string is stored as UTF-8, so its bytes are copied as they are. Nothing is encoded.
                let (from, to) = (string::byte_offset_of(&strings, string, start)?, string::byte_offset_of(&strings, string, end)?);
                fuel.spend_work(mc, (to - from) as u64)?;
                // The result is read-only, so a large part of a long string is not copied: the bytevector reads the bytes of the string.
                strings.utf8_of(string, from, to)?.value(mc)
            }
            Intrinsic::StringToVector => {
                let string = operands.get(0).as_string(&strings)?;
                let (start, end) = operands.range(string::len(&strings, string))?;
                Fault::check_room(mc, ragwort_common_types::vector::Vectors::room(end - start))?;
                let part = string::substring(&strings, string, start, end)?;
                TextArea::spend_chars(fuel, &strings, part)?;
                let vector = Vectors::new(mc).make(end - start, Value::VOID)?;
                let items = vector.items(mc);
                string::chars(&strings, part).enumerate().for_each(|(i, character)| items.set(mc, i, Value::char(character)));
                vector.value(mc)
            }
            Intrinsic::VectorToString => {
                let vector = EveryVector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let (start, end) = operands.range(vector.len(mc))?;
                // A character takes up to four bytes, in the scratch vector and in the string.
                Fault::check_room(mc, ragwort_common_types::string::Strings::room((end - start).saturating_mul(8)))?;
                fuel.spend_work(mc, (end - start) as u64)?;
                let mut chars = ScratchVec::new(mc);
                for i in start..end {
                    chars.push(vector.get(mc, i)?.ok_or(Fault::OutOfRange)?.as_character()?)?;
                }
                string::from_chars(&strings, chars.iter().copied())?.value()
            }
            Intrinsic::Utf8ToString => {
                let bytes = AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let (start, end) = operands.range(bytes.len(mc))?;
                Fault::check_room(mc, ragwort_common_types::string::Strings::room(end - start))?;
                fuel.spend_work(mc, (end - start) as u64)?;
                // The bytes are checked once. A large part of an external bytevector is not copied: the string reads the same bytes.
                strings.from_utf8_of(bytes, start, end)?.value()
            }
            Intrinsic::IsStringPrefix | Intrinsic::IsStringSuffix | Intrinsic::IsStringContains => {
                let (string, part) = (operands.get(0).as_string(&strings)?, operands.get(1).as_string(&strings)?);
                TextArea::spend_chars(fuel, &strings, string)?;
                return Ok(Value::boolean(match op {
                    Intrinsic::IsStringPrefix => string::starts_with(&strings, string, part)?,
                    Intrinsic::IsStringSuffix => string::ends_with(&strings, string, part)?,
                    _ => string::find(&strings, string, part, 0)?.is_some(),
                }));
            }
            Intrinsic::StringFind | Intrinsic::StringFindLast | Intrinsic::StringFindCursor | Intrinsic::StringFindLastCursor if !(2..=3).contains(&operands.count()) => {
                return Err(Fault::Arity);
            }
            Intrinsic::StringFind | Intrinsic::StringFindLast if operands.count() == 2 || operands.get(2).as_cursor().is_none() => {
                let (string, part) = (operands.get(0).as_string(&strings)?, operands.get(1).as_string(&strings)?);
                TextArea::spend_chars(fuel, &strings, string)?;
                let found = if op == Intrinsic::StringFind {
                    let from = if operands.count() == 3 {
                        operands.get(2).as_index()?
                    } else {
                        0
                    };
                    string::find(&strings, string, part, from)?
                } else {
                    let from = if operands.count() == 3 {
                        operands.get(2).as_index()?
                    } else {
                        string::len(&strings, string)
                    };
                    string::rfind(&strings, string, part, from)?
                };
                return Ok(found.map_or(Value::FALSE, |position| Value::small_fixnum(position as i64)));
            }
            // A search from a cursor, or one that returns a cursor, runs over byte offsets. Characters are counted only to return an index.
            Intrinsic::StringFind | Intrinsic::StringFindLast | Intrinsic::StringFindCursor | Intrinsic::StringFindLastCursor => {
                let (string, part) = (operands.get(0).as_string(&strings)?, operands.get(1).as_string(&strings)?);
                TextArea::spend_chars(fuel, &strings, string)?;
                let forward = matches!(op, Intrinsic::StringFind | Intrinsic::StringFindCursor);
                let found = if forward {
                    let from = if operands.count() == 3 {
                        TextArea::offset(&strings, string, operands.get(2))?
                    } else {
                        0
                    };
                    string::find_bytes(&strings, string, part, from)?
                } else {
                    let from = if operands.count() == 3 {
                        TextArea::offset(&strings, string, operands.get(2))?
                    } else {
                        string::byte_len(&strings, string)
                    };
                    string::rfind_bytes(&strings, string, part, from)?
                };
                let Some(found) = found else { return Ok(Value::FALSE) };
                if matches!(op, Intrinsic::StringFindCursor | Intrinsic::StringFindLastCursor) {
                    return TextArea::cursor_at(&strings, string, found);
                }
                return Ok(Value::small_fixnum(string::char_index(&strings, string, found)? as i64));
            }
            Intrinsic::StringCursorPrev => {
                let string = operands.get(0).as_string(&strings)?;
                let at = TextArea::cursor_in(&strings, string, operands.get(1))?;
                let (_, text) = TextArea::cursor_of(operands.get(1))?;
                return Value::cursor(string::byte_before(&strings, string, at)?, text).ok_or(Fault::OutOfRange);
            }
            Intrinsic::StringCursorToIndex => {
                let string = operands.get(0).as_string(&strings)?;
                TextArea::spend_chars(fuel, &strings, string)?;
                return Ok(Value::small_fixnum(string::char_index(&strings, string, TextArea::cursor_in(&strings, string, operands.get(1))?)? as i64));
            }
            Intrinsic::StringIndexToCursor => {
                let string = operands.get(0).as_string(&strings)?;
                TextArea::spend_chars(fuel, &strings, string)?;
                return TextArea::cursor_at(&strings, string, string::byte_offset_of(&strings, string, operands.get(1).as_index()?)?);
            }
            Intrinsic::StringCursorLt => {
                let ((first, first_text), (second, second_text)) = (TextArea::cursor_of(operands.get(0))?, TextArea::cursor_of(operands.get(1))?);
                // Positions in two different texts have no order.
                if first_text != second_text {
                    return Err(Fault::OutOfRange);
                }
                return Ok(Value::boolean(first < second));
            }
            Intrinsic::StringCursorOffset => return Ok(Value::small_fixnum(TextArea::cursor_of(operands.get(0))?.0 as i64)),
            Intrinsic::StringOffsetToCursor => {
                let string = operands.get(0).as_string(&strings)?;
                let at = operands.get(1).as_index()?;
                if !string::is_boundary(&strings, string, at) {
                    return Err(Fault::OutOfRange);
                }
                return TextArea::cursor_at(&strings, string, at);
            }
            Intrinsic::StringByteLength => return Ok(Value::small_fixnum(string::byte_len(&strings, operands.get(0).as_string(&strings)?) as i64)),
            Intrinsic::StringByteRef => {
                let string = operands.get(0).as_string(&strings)?;
                return Ok(Value::small_fixnum(i64::from(string::byte_at(&strings, string, operands.get(1).as_index()?)?)));
            }
            Intrinsic::StringSplit => {
                let string = operands.get(0).as_string(&strings)?;
                let sep = if operands.get(1).is_false() {
                    None
                } else {
                    Some(operands.get(1).as_string(&strings)?)
                };
                TextArea::spend_chars(fuel, &strings, string)?;
                TextArea::string_split(mc, string, sep, operands.get(2).is_true(), operands.get(3).is_true())?
            }
            Intrinsic::StringTrim => {
                let string = operands.get(0).as_string(&strings)?;
                let sep = if operands.get(1).is_false() {
                    None
                } else {
                    Some(operands.get(1).as_string(&strings)?)
                };
                TextArea::spend_chars(fuel, &strings, string)?;
                let (left, right, repeat) = (operands.get(2).is_true(), operands.get(3).is_true(), operands.get(4).is_true());
                TextArea::trimmed(&strings, string, sep, left, right, repeat)?.value()
            }
            Intrinsic::StringReplace => {
                let (string, from, to) = (operands.get(0).as_string(&strings)?, operands.get(1).as_string(&strings)?, operands.get(2).as_string(&strings)?);
                TextArea::spend_chars(fuel, &strings, string)?;
                TextArea::string_replace(mc, string, from, to, operands.get(3).is_true())?
            }
            _ => return Err(Fault::Malformed),
        };
        Ok(fuel.made(mc, made_of))
    }

    /// Evaluates a symbol or keyword conversion on `operands`.
    #[inline(always)]
    fn run_names<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::SymbolToString => Symbol::of(operands.get(0)).ok_or(Fault::WrongType)?.name(mc).value(),
            Intrinsic::StringToSymbol => {
                let strings = Strings::new(mc);
                let name = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
                fuel.made(mc, Symbols::of_arena(mc)?.intern(&strings, name)?.value(mc))
            }
            Intrinsic::StringToUninternedSymbol => {
                let strings = Strings::new(mc);
                let name = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
                fuel.made(mc, Symbols::of_arena(mc)?.unique(&strings, name)?.value(mc))
            }
            Intrinsic::Gensym => {
                let strings = Strings::new(mc);
                let symbols = Symbols::of_arena(mc)?;
                // The name is joined in the arena. The base is a text of the program, of any length.
                let base = if operands.count() == 0 {
                    string::from_str(&strings, "g")?
                } else if let Some(symbol) = Symbol::of(operands.get(0)) {
                    symbol.name(mc)
                } else {
                    strings.string(operands.get(0)).ok_or(Fault::WrongType)?
                };
                let number = string::from_str(&strings, &symbols.next_unique(mc).to_string())?;
                let name = string::concat(&strings, base, number)?;
                fuel.made(mc, symbols.unique(&strings, name)?.value(mc))
            }
            Intrinsic::IsSymbolInterned => Value::boolean(Symbol::of(operands.get(0)).ok_or(Fault::WrongType)?.is_interned(mc)),
            Intrinsic::KeywordToString => Keyword::of(operands.get(0)).ok_or(Fault::WrongType)?.symbol(mc).name(mc).value(),
            Intrinsic::StringToKeyword => {
                let strings = Strings::new(mc);
                let name = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
                let symbols = Symbols::of_arena(mc)?;
                let keyword = symbols.keyword(mc, symbols.intern(&strings, name)?)?;
                fuel.made(mc, keyword.value(mc))
            }
            Intrinsic::ExternalKind => {
                let name = ExternalRef::of(operands.get(0)).ok_or(Fault::WrongType)?.name(mc);
                fuel.made(mc, Symbols::of_arena(mc)?.intern_str(&Strings::new(mc), name)?.value(mc))
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::IsKeyword => Value::boolean(Keyword::of(operands.get(0)).is_some()),
            Intrinsic::IsSymbol => Value::boolean(Symbol::of(operands.get(0)).is_some()),
            Intrinsic::IsString => Value::boolean(Strings::new(mc).string(operands.get(0)).is_some()),
            Intrinsic::StringInterpolate if operands.count() == 0 => return Err(Fault::Arity),
            Intrinsic::StringInterpolate => TextArea::string_interpolate(mc, operands.get(0), operands.from(1), fuel)?,
            Intrinsic::IsChar => Value::boolean(operands.get(0).as_char().is_some()),
            Intrinsic::IsStringCursor => Value::boolean(operands.get(0).as_cursor().is_some()),
            Intrinsic::CharEq | Intrinsic::CharLt | Intrinsic::CharGt | Intrinsic::CharLe | Intrinsic::CharGe if operands.count() == 0 => {
                return Err(Fault::Arity);
            }
            Intrinsic::CharEq => Value::boolean(TextArea::compare_chars(Order::Eq, false, operands.from(0))?),
            Intrinsic::CharLt => Value::boolean(TextArea::compare_chars(Order::Lt, false, operands.from(0))?),
            Intrinsic::CharGt => Value::boolean(TextArea::compare_chars(Order::Gt, false, operands.from(0))?),
            Intrinsic::CharLe => Value::boolean(TextArea::compare_chars(Order::Le, false, operands.from(0))?),
            Intrinsic::CharGe => Value::boolean(TextArea::compare_chars(Order::Ge, false, operands.from(0))?),
            Intrinsic::StringLength => {
                let strings = Strings::new(mc);
                Value::small_fixnum(string::len(&strings, strings.string(operands.get(0)).ok_or(Fault::WrongType)?) as i64)
            }
            Intrinsic::StringAppend => TextArea::string_append(mc, operands.from(0), fuel)?,
            Intrinsic::Substring | Intrinsic::StringToList if !(1..=3).contains(&operands.count()) || op == Intrinsic::Substring && operands.count() == 1 => {
                return Err(Fault::Arity);
            }
            Intrinsic::Substring | Intrinsic::StringToList => {
                let strings = Strings::new(mc);
                let string = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
                let cursors = operands.count() > 1 && operands.get(1).as_cursor().is_some() || operands.count() > 2 && operands.get(2).as_cursor().is_some();
                let part = if cursors {
                    // With a cursor at either end, both ends are taken as byte offsets. No characters are counted for a cursor.
                    let start = TextArea::offset(&strings, string, operands.get(1))?;
                    let end = if operands.count() > 2 {
                        TextArea::offset(&strings, string, operands.get(2))?
                    } else {
                        string::byte_len(&strings, string)
                    };
                    string::substring_bytes(&strings, string, start, end)?
                } else {
                    let start = if operands.count() > 1 {
                        operands.get(1).as_index()?
                    } else {
                        0
                    };
                    let end = if operands.count() > 2 {
                        operands.get(2).as_index()?
                    } else {
                        string::len(&strings, string)
                    };
                    if (start, end) == (0, string::len(&strings, string)) {
                        string
                    } else {
                        string::substring(&strings, string, start, end)?
                    }
                };
                if op == Intrinsic::Substring {
                    fuel.made(mc, part.value())
                } else {
                    // The characters are gathered in a scratch vector first.
                    let count = string::len(&strings, part);
                    Fault::check_room(mc, ragwort_common_types::pair::Pairs::room(count).saturating_add(ragwort_common_types::vector::Vectors::room(count)))?;
                    fuel.spend_work(mc, count as u64)?;
                    let mut chars = ScratchVec::new(mc);
                    for character in string::chars(&strings, part) {
                        chars.push(Value::char(character))?;
                    }
                    fuel.made(mc, Pairs::new(mc).list(&chars)?)
                }
            }
            Intrinsic::StringEq | Intrinsic::StringLt | Intrinsic::StringGt | Intrinsic::StringLe | Intrinsic::StringGe if operands.count() == 0 => {
                return Err(Fault::Arity);
            }
            Intrinsic::StringEq => Value::boolean(TextArea::compare_strings(mc, Order::Eq, false, operands.from(0), fuel)?),
            Intrinsic::StringLt => Value::boolean(TextArea::compare_strings(mc, Order::Lt, false, operands.from(0), fuel)?),
            Intrinsic::StringGt => Value::boolean(TextArea::compare_strings(mc, Order::Gt, false, operands.from(0), fuel)?),
            Intrinsic::StringLe => Value::boolean(TextArea::compare_strings(mc, Order::Le, false, operands.from(0), fuel)?),
            Intrinsic::StringGe => Value::boolean(TextArea::compare_strings(mc, Order::Ge, false, operands.from(0), fuel)?),
            Intrinsic::StringJoin if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            Intrinsic::StringJoin => {
                let separator = if operands.count() == 2 {
                    Some(operands.get(1))
                } else {
                    None
                };
                TextArea::string_join(mc, operands.get(0), separator, fuel)?
            }
            Intrinsic::CharToInteger => Value::small_fixnum(i64::from(u32::from(operands.get(0).as_char().ok_or(Fault::WrongType)?))),
            Intrinsic::IntegerToChar => {
                let code = operands.get(0).as_fixnum().ok_or_else(|| operands.get(0).not_fixnum(mc))?;
                Value::char(u32::try_from(code).ok().and_then(char::from_u32).ok_or(Fault::OutOfRange)?)
            }
            _ => return Err(Fault::Malformed),
        })
    }
}
