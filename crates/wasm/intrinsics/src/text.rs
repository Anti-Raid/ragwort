//! Character, string, symbol and keyword intrinsics.

use ragwort_types::bytevector::AnyBytevector;
use ragwort_types::external::ExternalRef;
use ragwort_types::gc::{Mutation, ScratchVec, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::string::{self, Str, StrError, Strings};
use ragwort_types::symbol::{Keyword, Symbol, Symbols};
use ragwort_types::vector::{EveryVector, Vectors};
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::printer::PrinterDef;
use crate::Fault;

use ragwort_vm_core::kind::{Kind, Kinds};

use super::{Operands, Argument, Bounds, facts};
use ragwort_vm_core::printer::Printers;

impl TextGroup {
    /// Evaluates `string-cursor=?` and `string-cursor-after`.
    #[inline(never)]
    pub(super) fn cursors<'gc>(self, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        if self == TextGroup::StringCursorEq {
            let (first, second) = (TextGroup::cursor_of(operands.get(0))?, TextGroup::cursor_of(operands.get(1))?);
            return Ok(Value::boolean(first == second));
        }
        let (at, text) = TextGroup::cursor_of(operands.get(0))?;
        let character = operands.get(1).as_char().ok_or(Fault::WrongType)?;
        Value::cursor(at + character.len_utf8(), text).ok_or(Fault::OutOfRange)
    }
}

impl TextGroup {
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
        let (at, text) = TextGroup::cursor_of(value)?;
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
        let at = TextGroup::cursor_in(strings, string, value)?;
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

impl TextGroup {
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
        while left && start + width <= end && TextGroup::matches_at(strings, string, sep, width, start)? {
            start += width;
            if !repeat {
                break;
            }
        }
        while right && end >= start + width && TextGroup::matches_at(strings, string, sep, width, end - width)? {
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
                    TextGroup::trimmed(&strings, string, Some(sep), true, true, repeat)?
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
                    TextGroup::print_part(mc, printer, part, fuel, &mut text)?;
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

/// The operations of the group `text`.
#[derive(ragwort_vm_core::Group)]
#[group(name = "text", number = 3, calls = TextGroup::dispatch)]
pub enum TextGroup {
    /// `(string-length s)`: returns the character count (Unicode scalar values) of string `s`.
    #[op("string-length", 1, FOLD | TRUTHY)] StringLength,
    /// `(string-append s ...)`: concatenates string arguments into a newly constructed string, using
    /// shared immutable representations for long strings to avoid copying.
    #[op("string-append", -1, TRUTHY)] StringAppend,
    /// `(substring s start [end])`: extracts a substring of `s` over index range `[start, end)`
    /// (defaulting `end` to the length of `s`). `start` and `end` are character indices or string cursors.
    #[op("substring", ragwort_vm_core::frame::Shape::between(2, 3), TRUTHY)] Substring,
    /// `(string-ref s k)`: returns the `k`th character (zero-indexed Unicode scalar value) of string `s`.
    /// `k` can also be a string cursor, which gives the character at the cursor.
    #[op("string-ref", 2, FOLD | TRUTHY)] StringRef,
    /// `(string=? s1 s2 ...)`: returns `#t` if all string arguments contain identical sequences
    /// of characters; all arguments are checked for correct types even if a comparison fails.
    #[op("string=?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] StringEq,
    /// `(string<? s1 s2 ...)`: returns `#t` if the string arguments form a strictly increasing
    /// sequence in lexicographical order by Unicode code point.
    #[op("string<?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] StringLt,
    /// `(string>? s1 s2 ...)`: returns `#t` if the string arguments form a strictly decreasing
    /// sequence in lexicographical order by Unicode code point.
    #[op("string>?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] StringGt,
    /// `(string<=? s1 s2 ...)`: returns `#t` if the string arguments form a monotonically
    /// non-decreasing sequence in lexicographical order by Unicode code point.
    #[op("string<=?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] StringLe,
    /// `(string>=? s1 s2 ...)`: returns `#t` if the string arguments form a monotonically
    /// non-increasing sequence in lexicographical order by Unicode code point.
    #[op("string>=?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] StringGe,
    /// `(string->list s [start [end]])`: returns a newly allocated list of characters from string
    /// `s` within the optional index range `[start, end)`.
    #[op("string->list", ragwort_vm_core::frame::Shape::between(1, 3), TRUTHY)] StringToList,
    /// `(string-join strs [sep])`: concatenates the elements of string list `strs`, inserting
    /// delimiter `sep` (default `" "`) between adjacent elements.
    #[op("string-join", ragwort_vm_core::frame::Shape::between(1, 2), TRUTHY)] StringJoin,
    /// `(char->integer c)`: returns the Unicode code point of character `c` as an exact integer.
    #[op("char->integer", 1, FOLD | TRUTHY)] CharToInteger,
    /// `(integer->char n)`: converts an exact integer code point `n` into a character, requiring
    /// `n` to be a valid Unicode scalar value (in `0..=0xD7FF` or `0xE000..=0x10FFFF`).
    #[op("integer->char", 1, FOLD | TRUTHY)] IntegerToChar,
    /// `(char-alphabetic? c)`: returns `#t` if character `c` possesses the Unicode `Alphabetic`
    /// property, and `#f` otherwise.
    #[op("char-alphabetic?", 1, FOLD)] IsCharAlphabetic,
    /// `(char-numeric? c)`: returns `#t` if character `c` is a decimal digit in any Unicode script,
    /// and `#f` otherwise.
    #[op("char-numeric?", 1, FOLD)] IsCharNumeric,
    /// `(char-whitespace? c)`: returns `#t` if character `c` possesses the Unicode `White_Space`
    /// property, and `#f` otherwise.
    #[op("char-whitespace?", 1, FOLD)] IsCharWhitespace,
    /// `(char-upper-case? c)`: returns `#t` if character `c` possesses the Unicode `Uppercase`
    /// property, and `#f` otherwise.
    #[op("char-upper-case?", 1, FOLD)] IsCharUpperCase,
    /// `(char-lower-case? c)`: returns `#t` if character `c` possesses the Unicode `Lowercase`
    /// property, and `#f` otherwise.
    #[op("char-lower-case?", 1, FOLD)] IsCharLowerCase,
    /// `(digit-value c)`: returns the numeric value (0–9) of character `c` if it represents a
    /// decimal digit in any Unicode script, or `#f` otherwise.
    #[op("digit-value", 1, FOLD)] DigitValue,
    /// `(char-upcase c)`: returns the uppercase mapping of character `c` if the mapping produces
    /// a single character, or `c` unchanged if multi-character expansion is required.
    #[op("char-upcase", 1, FOLD | TRUTHY)] CharUpcase,
    /// `(char-downcase c)`: returns the lowercase mapping of character `c` if the mapping
    /// produces a single character, or `c` unchanged otherwise.
    #[op("char-downcase", 1, FOLD | TRUTHY)] CharDowncase,
    /// `(char-foldcase c)`: returns the Unicode case-folded equivalent of character `c` if the
    /// result is a single character, or `c` unchanged otherwise.
    #[op("char-foldcase", 1, FOLD | TRUTHY)] CharFoldcase,
    /// `(char-ci=? c1 c2 ...)`: case-insensitive character equality; returns `#t` if all arguments
    /// are equal after Unicode case-folding.
    #[op("char-ci=?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] CharCiEq,
    /// `(char-ci<? c1 c2 ...)`: returns `#t` if the characters form a strictly increasing sequence
    /// after Unicode case-folding.
    #[op("char-ci<?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] CharCiLt,
    /// `(char-ci>? c1 c2 ...)`: returns `#t` if the characters form a strictly decreasing sequence
    /// after Unicode case-folding.
    #[op("char-ci>?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] CharCiGt,
    /// `(char-ci<=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-decreasing
    /// sequence after Unicode case-folding.
    #[op("char-ci<=?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] CharCiLe,
    /// `(char-ci>=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-increasing
    /// sequence after Unicode case-folding.
    #[op("char-ci>=?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] CharCiGe,
    /// `(make-string k [c])`: allocates a newly constructed string of length `k` filled with
    /// character `c` (defaulting to space `' '`).
    #[op("make-string", ragwort_vm_core::frame::Shape::between(1, 2), TRUTHY)] MakeString,
    /// `(list->string chars)`: constructs and returns a string from a proper list of characters `chars`.
    #[op("list->string", 1, TRUTHY)] ListToString,
    /// `(string-upcase s)`: returns a newly allocated string containing the full Unicode uppercase
    /// mapping of `s`, expanding single characters to multi-character sequences where standard
    /// mappings require.
    #[op("string-upcase", 1, TRUTHY)] StringUpcase,
    /// `(string-downcase s)`: returns a newly allocated string containing the full Unicode
    /// lowercase mapping of `s`.
    #[op("string-downcase", 1, TRUTHY)] StringDowncase,
    /// `(string-foldcase s)`: returns a newly allocated string transformed according to full
    /// Unicode case folding, normalizing case distinctions for case-insensitive comparisons.
    #[op("string-foldcase", 1, TRUTHY)] StringFoldcase,
    /// `(string-ci=? s1 s2 ...)`: returns `#t` if all string arguments are identical after applying
    /// full Unicode case folding.
    #[op("string-ci=?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] StringCiEq,
    /// `(string-ci<? s1 s2 ...)`: returns `#t` if the strings form a strictly increasing sequence
    /// under Unicode case-folded lexicographical comparison.
    #[op("string-ci<?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] StringCiLt,
    /// `(string-ci>? s1 s2 ...)`: returns `#t` if the strings form a strictly decreasing sequence
    /// under Unicode case-folded lexicographical comparison.
    #[op("string-ci>?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] StringCiGt,
    /// `(string-ci<=? s1 s2 ...)`: returns `#t` if the strings form a monotonically non-decreasing
    /// sequence under Unicode case-folded lexicographical comparison.
    #[op("string-ci<=?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] StringCiLe,
    /// `(string-ci>=? s1 s2 ...)`: returns `#t` if the strings form a monotonically non-increasing
    /// sequence under Unicode case-folded lexicographical comparison.
    #[op("string-ci>=?", ragwort_vm_core::frame::Shape::at_least(1), FOLD)] StringCiGe,
    /// `(string->vector s [start [end]])`: allocates a mutable vector containing the characters of
    /// string `s` within index range `[start, end)`.
    #[op("string->vector", ragwort_vm_core::frame::Shape::between(1, 3), TRUTHY)] StringToVector,
    /// `(vector->string v [start [end]])`: constructs a string from the characters in vector `v`
    /// within index range `[start, end)`.
    #[op("vector->string", ragwort_vm_core::frame::Shape::between(1, 3), TRUTHY)] VectorToString,
    /// `(string->utf8 s [start [end]])`: returns the UTF-8 bytes of the characters of `s` in range `[start, end)`
    /// as a read-only bytevector. A large part of a long string is not copied. `bytevector-copy` gives bytes that can be written.
    #[op("string->utf8", ragwort_vm_core::frame::Shape::between(1, 3), TRUTHY)] StringToUtf8,
    /// `(utf8->string bv [start [end]])`: decodes the bytes of bytevector `bv` in range `[start, end)`
    /// into a string, raising a fault if the bytes do not form valid UTF-8.
    #[op("utf8->string", ragwort_vm_core::frame::Shape::between(1, 3), TRUTHY)] Utf8ToString,
    /// `(string-prefix? s prefix)`: returns `#t` if string `s` begins with `prefix`, and `#f`
    /// otherwise.
    #[op("string-prefix?", 2, FOLD)] IsStringPrefix,
    /// `(string-suffix? s suffix)`: returns `#t` if string `s` ends with `suffix`, and `#f`
    /// otherwise.
    #[op("string-suffix?", 2, FOLD)] IsStringSuffix,
    /// `(string-contains? s part)`: returns `#t` if substring `part` occurs anywhere within
    /// string `s`, and `#f` otherwise.
    #[op("string-contains?", 2, FOLD)] IsStringContains,
    /// `(string-find s part [start])`: returns the character index of the first occurrence of
    /// `part` in `s` at or after `start`, or `#f` if not found. `start` is a character index or a string cursor.
    #[op("string-find", ragwort_vm_core::frame::Shape::between(2, 3), FOLD)] StringFind,
    /// `(string-find-last s part [end])`: returns the character index of the last occurrence of
    /// `part` in `s` ending before index `end`, or `#f` if not found. `end` is a character index or a string cursor.
    #[op("string-find-last", ragwort_vm_core::frame::Shape::between(2, 3), FOLD)] StringFindLast,
    /// `(string-find-cursor s part [start])`: like `string-find`, but returns a string cursor at the occurrence.
    /// No characters are counted, so the search takes the same time in any text.
    #[op("string-find-cursor", ragwort_vm_core::frame::Shape::between(2, 3))] StringFindCursor,
    /// `(string-find-last-cursor s part [end])`: like `string-find-last`, but returns a string cursor at the occurrence.
    #[op("string-find-last-cursor", ragwort_vm_core::frame::Shape::between(2, 3))] StringFindLastCursor,
    /// `(string-cursor-start s)`: returns the cursor at the first character of string `s`.
    #[op("string-cursor-start", 1, TRUTHY)] StringCursorStart,
    /// `(string-cursor-end s)`: returns the cursor after the last character of string `s`.
    #[op("string-cursor-end", 1, TRUTHY)] StringCursorEnd,
    /// `(string-cursor-next s cursor)`: returns the cursor one character after `cursor` in string `s`. It is an error at the end of `s`.
    #[op("string-cursor-next", 2, TRUTHY)] StringCursorNext,
    /// `(string-cursor-prev s cursor)`: returns the cursor one character before `cursor` in string `s`. It is an error at the start of `s`.
    #[op("string-cursor-prev", 2, TRUTHY)] StringCursorPrev,
    /// `(string-cursor->index s cursor)`: returns the character index of `cursor` in string `s`. The characters before it are counted.
    #[op("string-cursor->index", 2, TRUTHY)] StringCursorToIndex,
    /// `(string-index->cursor s k)`: returns the cursor at character index `k` of string `s`. The characters before it are counted.
    #[op("string-index->cursor", 2, TRUTHY)] StringIndexToCursor,
    /// `(string-cursor<? a b)`: returns `#t` if cursor `a` is before cursor `b`. It is an error if the two were made for different texts.
    #[op("string-cursor<?", 2)] StringCursorLt,
    /// `(string-cursor-offset cursor)`: returns the byte offset that `cursor` holds, as an exact integer.
    #[op("string-cursor-offset", 1, TRUTHY)] StringCursorOffset,
    /// `(string-offset->cursor s offset)`: returns the cursor at byte offset `offset` of string `s`. It is an error if no character starts there.
    #[op("string-offset->cursor", 2, TRUTHY)] StringOffsetToCursor,
    /// `(string-byte-length s)`: returns the number of bytes that string `s` takes as UTF-8.
    #[op("string-byte-length", 1, FOLD | TRUTHY)] StringByteLength,
    /// `(string-byte-ref s offset)`: returns the byte at byte offset `offset` of the UTF-8 of string `s`, as an exact integer.
    #[op("string-byte-ref", 2, FOLD | TRUTHY)] StringByteRef,
    /// `(string-split s sep trim? repeat?)`: splits `s` by delimiter string `sep` (or runs of
    /// whitespace if `sep` is `#f`), returning a list of substrings with optional boundary trimming
    /// (`trim?`) and collapsing of repeated delimiters (`repeat?`).
    #[op("string-split", 4, TRUTHY)] StringSplit,
    /// `(string-trim s sep left? right? repeat?)`: strips occurrences of delimiter `sep` (or
    /// whitespace if `sep` is `#f`) from the start (`left?`) and/or end (`right?`) of string `s`,
    /// collapsing repeated occurrences if `repeat?` is true.
    #[op("string-trim", 5, TRUTHY)] StringTrim,
    /// `(string-replace s from to all?)`: replaces occurrences of substring `from` with `to` in
    /// string `s`, substituting all matches if `all?` is true or only the first match if `#f`.
    #[op("string-replace", 4, TRUTHY)] StringReplace,
    /// `(symbol->string s)`: returns the string representation of interned symbol `s`.
    #[op("symbol->string", 1)] SymbolToString,
    /// `(string->symbol s)`: interns string `s` and returns the corresponding canonical symbol.
    #[op("string->symbol", 1)] StringToSymbol,
    /// `(gensym [base])`: returns a new symbol that is not interned, so it is `eq?` to no other symbol. Its name is `base`, a
    /// string or a symbol, and a number. Without `base` it starts with `g`.
    #[op("gensym", ragwort_vm_core::frame::Shape::between(0, 1), TRUTHY)] Gensym,
    /// `(string->uninterned-symbol s)`: returns a new symbol named `s` that is not interned.
    #[op("string->uninterned-symbol", 1, TRUTHY)] StringToUninternedSymbol,
    /// `(symbol-interned? symbol)`: whether `symbol` is the interned symbol of its name.
    #[op("symbol-interned?", 1, FOLD)] IsSymbolInterned,
    /// `(keyword->string k)`: returns the string name of keyword `k`, excluding its leading `#:`. 
    #[op("keyword->string", 1)] KeywordToString,
    /// `(string->keyword s)`: constructs an interned keyword corresponding to identifier string
    /// `s` (read as `#:s`).
    #[op("string->keyword", 1)] StringToKeyword,
    /// `(external-kind x)`: returns the name of the kind of external reference `x`, as a symbol. The host chose the name.
    #[op("external-kind", 1, REORDER | TRUTHY)] ExternalKind,
    /// `(keyword? x)`: returns `#t` if `x` is a keyword (e.g. `#:name`), and `#f` otherwise.
    #[op("keyword?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Keyword))] IsKeyword,
    /// `(symbol? x)`: returns `#t` if `x` is an interned symbol, and `#f` otherwise.
    #[op("symbol?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Symbol))] IsSymbol,
    /// `(string? x)`: returns `#t` if `x` is a string, and `#f` otherwise.
    #[op("string?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::String))] IsString,
    /// `(string-interpolate printer part ...)`: concatenates `part ...` into a string, passing non-string parts through `printer` (like `display`). If `printer` is `#f`, falls back to the arena's printer (or requires all parts to be strings if none is configured). Emitted by the expander for interpolated strings; see [`crate::printer`].
    #[op("string-interpolate", -1, TRUTHY, returns = Kinds::of(Kind::String))] StringInterpolate,
    /// `char?`: returns `#t` if `x` is a character (Unicode scalar value), and `#f` otherwise.
    #[op("char?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Char))] IsChar,
    /// `(string-cursor? x)`: returns `#t` if `x` is a string cursor (an O(1) position tied to a specific string's text; passing it to a different string raises an error), and `#f` otherwise.
    #[op("string-cursor?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::StringCursor))] IsStringCursor,
    /// `(string-cursor=? a b)`: returns `#t` if cursors `a` and `b` denote the same position in the same text (equivalent to `eqv?`).
    #[op("string-cursor=?", 2, DIRECT)] StringCursorEq,
    /// `(string-cursor-after cursor c)`: returns the cursor immediately following character `c` (which must be the character at `cursor`), avoiding a string read.
    #[op("string-cursor-after", 2, FOLD | TRUTHY | DIRECT)] StringCursorAfter,
    /// `(char=? c1 c2 ...)`: returns `#t` if all character arguments have identical Unicode code
    /// points; validates character types across all arguments even if an inequality is found.
    #[op("char=?", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] CharEq,
    /// `(char<? c1 c2 ...)`: returns `#t` if the characters form a strictly increasing sequence
    /// by Unicode code point value.
    #[op("char<?", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] CharLt,
    /// `(char>? c1 c2 ...)`: returns `#t` if the characters form a strictly decreasing sequence
    /// by Unicode code point value.
    #[op("char>?", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] CharGt,
    /// `(char<=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-decreasing
    /// sequence by Unicode code point value.
    #[op("char<=?", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] CharLe,
    /// `(char>=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-increasing
    /// sequence by Unicode code point value.
    #[op("char>=?", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] CharGe,
}

impl TextGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match self {
            TextGroup::CharCiEq | TextGroup::CharCiGe | TextGroup::CharCiGt | TextGroup::CharCiLe | TextGroup::CharCiLt | TextGroup::CharDowncase | TextGroup::CharFoldcase | TextGroup::CharUpcase | TextGroup::DigitValue | TextGroup::IsCharAlphabetic | TextGroup::IsCharLowerCase | TextGroup::IsCharNumeric | TextGroup::IsCharUpperCase | TextGroup::IsCharWhitespace | TextGroup::IsStringContains | TextGroup::IsStringPrefix | TextGroup::IsStringSuffix | TextGroup::ListToString | TextGroup::MakeString | TextGroup::StringByteLength | TextGroup::StringByteRef | TextGroup::StringCiEq | TextGroup::StringCiGe | TextGroup::StringCiGt | TextGroup::StringCiLe | TextGroup::StringCiLt | TextGroup::StringCursorLt | TextGroup::StringCursorOffset | TextGroup::StringCursorPrev | TextGroup::StringCursorToIndex | TextGroup::StringDowncase | TextGroup::StringFind | TextGroup::StringFindCursor | TextGroup::StringFindLast | TextGroup::StringFindLastCursor | TextGroup::StringFoldcase | TextGroup::StringIndexToCursor | TextGroup::StringOffsetToCursor | TextGroup::StringReplace | TextGroup::StringSplit | TextGroup::StringToUtf8 | TextGroup::StringToVector | TextGroup::StringTrim | TextGroup::StringUpcase | TextGroup::Utf8ToString | TextGroup::VectorToString => self.run_text(cx.mc, operands, &mut *cx.fuel),
            TextGroup::ExternalKind | TextGroup::KeywordToString | TextGroup::StringToKeyword | TextGroup::StringToSymbol | TextGroup::SymbolToString | TextGroup::Gensym | TextGroup::StringToUninternedSymbol | TextGroup::IsSymbolInterned => self.run_names(cx.mc, operands, &mut *cx.fuel),
            TextGroup::StringCursorEnd | TextGroup::StringCursorNext | TextGroup::StringCursorStart | TextGroup::StringRef => self.run_cursors(cx.mc, operands),
            TextGroup::StringLength | TextGroup::StringAppend | TextGroup::Substring | TextGroup::StringToList | TextGroup::StringEq | TextGroup::StringLt | TextGroup::StringGt | TextGroup::StringLe | TextGroup::StringGe | TextGroup::StringJoin | TextGroup::CharToInteger | TextGroup::IntegerToChar => self.run_root(cx.mc, operands, &mut *cx.fuel),
            TextGroup::IsKeyword | TextGroup::IsSymbol | TextGroup::IsString | TextGroup::StringInterpolate | TextGroup::IsChar | TextGroup::IsStringCursor | TextGroup::CharEq | TextGroup::CharLt | TextGroup::CharGt | TextGroup::CharLe | TextGroup::CharGe => self.run_root(cx.mc, operands, &mut *cx.fuel),
            TextGroup::StringCursorEq | TextGroup::StringCursorAfter => self.cursors(operands),
        }
    }

    /// Evaluates `string-ref` and the intrinsics that a loop over a string with cursors calls on each step.
    #[inline(always)]
    fn run_cursors<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        let strings = Strings::new(mc);
        let string = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
        match self {
            TextGroup::StringRef => {
                let position = operands.get(1);
                let character = if position.as_cursor().is_some() {
                    string::char_at_byte(&strings, string, TextGroup::cursor_in(&strings, string, position)?)?.0
                } else {
                    string::char_at(&strings, string, position.as_index()?)?
                };
                Ok(Value::char(character))
            }
            TextGroup::StringCursorStart => TextGroup::cursor_at(&strings, string, 0),
            TextGroup::StringCursorEnd => TextGroup::cursor_at(&strings, string, string::byte_len(&strings, string)),
            TextGroup::StringCursorNext => {
                let at = TextGroup::cursor_in(&strings, string, operands.get(1))?;
                // The new cursor is for the same text, so it carries the same hash.
                let (_, text) = TextGroup::cursor_of(operands.get(1))?;
                Value::cursor(at + string::char_at_byte(&strings, string, at)?.1, text).ok_or(Fault::OutOfRange)
            }
            _ => Err(Fault::Malformed),
        }
    }

    /// Evaluates advanced character and string manipulation intrinsics on `operands`.
    #[inline(always)]
    fn run_text<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let strings = Strings::new(mc);
        let made_of = match self {
            TextGroup::IsCharAlphabetic => return Ok(Value::boolean(operands.get(0).as_character()?.is_alphabetic())),
            TextGroup::IsCharNumeric => return Ok(Value::boolean(string::digit_value(operands.get(0).as_character()?).is_some())),
            TextGroup::IsCharWhitespace => return Ok(Value::boolean(operands.get(0).as_character()?.is_whitespace())),
            TextGroup::IsCharUpperCase => return Ok(Value::boolean(operands.get(0).as_character()?.is_uppercase())),
            TextGroup::IsCharLowerCase => return Ok(Value::boolean(operands.get(0).as_character()?.is_lowercase())),
            TextGroup::DigitValue => return Ok(string::digit_value(operands.get(0).as_character()?).map_or(Value::FALSE, |digit| Value::small_fixnum(i64::from(digit)))),
            TextGroup::CharUpcase => return Ok(Value::char(string::upcase_char(operands.get(0).as_character()?))),
            TextGroup::CharDowncase => return Ok(Value::char(string::downcase_char(operands.get(0).as_character()?))),
            TextGroup::CharFoldcase => return Ok(Value::char(string::foldcase_char(operands.get(0).as_character()?))),
            TextGroup::CharCiEq | TextGroup::CharCiLt | TextGroup::CharCiGt | TextGroup::CharCiLe | TextGroup::CharCiGe if operands.count() == 0 => return Err(Fault::Arity),
            TextGroup::CharCiEq => return Ok(Value::boolean(TextGroup::compare_chars(Order::Eq, true, operands.from(0))?)),
            TextGroup::CharCiLt => return Ok(Value::boolean(TextGroup::compare_chars(Order::Lt, true, operands.from(0))?)),
            TextGroup::CharCiGt => return Ok(Value::boolean(TextGroup::compare_chars(Order::Gt, true, operands.from(0))?)),
            TextGroup::CharCiLe => return Ok(Value::boolean(TextGroup::compare_chars(Order::Le, true, operands.from(0))?)),
            TextGroup::CharCiGe => return Ok(Value::boolean(TextGroup::compare_chars(Order::Ge, true, operands.from(0))?)),
            TextGroup::StringCiEq | TextGroup::StringCiLt | TextGroup::StringCiGt | TextGroup::StringCiLe | TextGroup::StringCiGe if operands.count() == 0 => {
                return Err(Fault::Arity);
            }
            TextGroup::StringCiEq => return Ok(Value::boolean(TextGroup::compare_strings(mc, Order::Eq, true, operands.from(0), fuel)?)),
            TextGroup::StringCiLt => return Ok(Value::boolean(TextGroup::compare_strings(mc, Order::Lt, true, operands.from(0), fuel)?)),
            TextGroup::StringCiGt => return Ok(Value::boolean(TextGroup::compare_strings(mc, Order::Gt, true, operands.from(0), fuel)?)),
            TextGroup::StringCiLe => return Ok(Value::boolean(TextGroup::compare_strings(mc, Order::Le, true, operands.from(0), fuel)?)),
            TextGroup::StringCiGe => return Ok(Value::boolean(TextGroup::compare_strings(mc, Order::Ge, true, operands.from(0), fuel)?)),
            TextGroup::MakeString if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            TextGroup::MakeString => {
                let len = operands.get(0).as_index()?;
                let fill = if operands.count() == 2 {
                    operands.get(1).as_character()?
                } else {
                    ' '
                };
                Fault::check_room(mc, ragwort_types::string::Strings::room(len.saturating_mul(fill.len_utf8())))?;
                fuel.spend_work(mc, len as u64)?;
                string::repeat(&strings, fill, len)?.value()
            }
            TextGroup::ListToString => {
                let pairs = Pairs::new(mc);
                let len = pairs.list_len(operands.get(0)).ok_or(Fault::WrongType)?;
                // A character takes up to four bytes, in the scratch vector and in the string.
                Fault::check_room(mc, ragwort_types::string::Strings::room(usize::try_from(len).unwrap_or(usize::MAX).saturating_mul(8)))?;
                fuel.spend_work(mc, len)?;
                let mut chars = ScratchVec::new(mc);
                for item in pairs.elements(operands.get(0)) {
                    chars.push(item.as_character()?)?;
                }
                string::from_chars(&strings, chars.iter().copied())?.value()
            }
            TextGroup::StringUpcase | TextGroup::StringDowncase | TextGroup::StringFoldcase => {
                let string = operands.get(0).as_string(&strings)?;
                Fault::check_room(mc, ragwort_types::string::Strings::room(string::byte_len(&strings, string)))?;
                TextGroup::spend_chars(fuel, &strings, string)?;
                let mapped = match self {
                    TextGroup::StringUpcase => string::upcase(&strings, string)?,
                    TextGroup::StringDowncase => string::downcase(&strings, string)?,
                    _ => string::foldcase(&strings, string)?,
                };
                mapped.value()
            }
            TextGroup::StringToVector | TextGroup::VectorToString | TextGroup::StringToUtf8 | TextGroup::Utf8ToString if !(1..=3).contains(&operands.count()) => {
                return Err(Fault::Arity);
            }
            TextGroup::StringToUtf8 => {
                let string = operands.get(0).as_string(&strings)?;
                let (start, end) = operands.range(string::len(&strings, string))?;
                // A string is stored as UTF-8, so its bytes are copied as they are. Nothing is encoded.
                let (from, to) = (string::byte_offset_of(&strings, string, start)?, string::byte_offset_of(&strings, string, end)?);
                fuel.spend_work(mc, (to - from) as u64)?;
                // The result is read-only, so a large part of a long string is not copied: the bytevector reads the bytes of the string.
                strings.utf8_of(string, from, to)?.value(mc)
            }
            TextGroup::StringToVector => {
                let string = operands.get(0).as_string(&strings)?;
                let (start, end) = operands.range(string::len(&strings, string))?;
                Fault::check_room(mc, ragwort_types::vector::Vectors::room(end - start))?;
                let part = string::substring(&strings, string, start, end)?;
                TextGroup::spend_chars(fuel, &strings, part)?;
                let vector = Vectors::new(mc).make(end - start, Value::VOID)?;
                let items = vector.items(mc);
                string::chars(&strings, part).enumerate().for_each(|(i, character)| items.set(mc, i, Value::char(character)));
                vector.value(mc)
            }
            TextGroup::VectorToString => {
                let vector = EveryVector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let (start, end) = operands.range(vector.len(mc))?;
                // A character takes up to four bytes, in the scratch vector and in the string.
                Fault::check_room(mc, ragwort_types::string::Strings::room((end - start).saturating_mul(8)))?;
                fuel.spend_work(mc, (end - start) as u64)?;
                let mut chars = ScratchVec::new(mc);
                for i in start..end {
                    chars.push(vector.get(mc, i)?.ok_or(Fault::OutOfRange)?.as_character()?)?;
                }
                string::from_chars(&strings, chars.iter().copied())?.value()
            }
            TextGroup::Utf8ToString => {
                let bytes = AnyBytevector::of(operands.get(0)).ok_or(Fault::WrongType)?;
                let (start, end) = operands.range(bytes.len(mc))?;
                Fault::check_room(mc, ragwort_types::string::Strings::room(end - start))?;
                fuel.spend_work(mc, (end - start) as u64)?;
                // The bytes are checked once. A large part of an external bytevector is not copied: the string reads the same bytes.
                strings.from_utf8_of(bytes, start, end)?.value()
            }
            TextGroup::IsStringPrefix | TextGroup::IsStringSuffix | TextGroup::IsStringContains => {
                let (string, part) = (operands.get(0).as_string(&strings)?, operands.get(1).as_string(&strings)?);
                TextGroup::spend_chars(fuel, &strings, string)?;
                return Ok(Value::boolean(match self {
                    TextGroup::IsStringPrefix => string::starts_with(&strings, string, part)?,
                    TextGroup::IsStringSuffix => string::ends_with(&strings, string, part)?,
                    _ => string::find(&strings, string, part, 0)?.is_some(),
                }));
            }
            TextGroup::StringFind | TextGroup::StringFindLast | TextGroup::StringFindCursor | TextGroup::StringFindLastCursor if !(2..=3).contains(&operands.count()) => {
                return Err(Fault::Arity);
            }
            TextGroup::StringFind | TextGroup::StringFindLast if operands.count() == 2 || operands.get(2).as_cursor().is_none() => {
                let (string, part) = (operands.get(0).as_string(&strings)?, operands.get(1).as_string(&strings)?);
                TextGroup::spend_chars(fuel, &strings, string)?;
                let found = if self == TextGroup::StringFind {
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
            TextGroup::StringFind | TextGroup::StringFindLast | TextGroup::StringFindCursor | TextGroup::StringFindLastCursor => {
                let (string, part) = (operands.get(0).as_string(&strings)?, operands.get(1).as_string(&strings)?);
                TextGroup::spend_chars(fuel, &strings, string)?;
                let forward = matches!(self, TextGroup::StringFind | TextGroup::StringFindCursor);
                let found = if forward {
                    let from = if operands.count() == 3 {
                        TextGroup::offset(&strings, string, operands.get(2))?
                    } else {
                        0
                    };
                    string::find_bytes(&strings, string, part, from)?
                } else {
                    let from = if operands.count() == 3 {
                        TextGroup::offset(&strings, string, operands.get(2))?
                    } else {
                        string::byte_len(&strings, string)
                    };
                    string::rfind_bytes(&strings, string, part, from)?
                };
                let Some(found) = found else { return Ok(Value::FALSE) };
                if matches!(self, TextGroup::StringFindCursor | TextGroup::StringFindLastCursor) {
                    return TextGroup::cursor_at(&strings, string, found);
                }
                return Ok(Value::small_fixnum(string::char_index(&strings, string, found)? as i64));
            }
            TextGroup::StringCursorPrev => {
                let string = operands.get(0).as_string(&strings)?;
                let at = TextGroup::cursor_in(&strings, string, operands.get(1))?;
                let (_, text) = TextGroup::cursor_of(operands.get(1))?;
                return Value::cursor(string::byte_before(&strings, string, at)?, text).ok_or(Fault::OutOfRange);
            }
            TextGroup::StringCursorToIndex => {
                let string = operands.get(0).as_string(&strings)?;
                TextGroup::spend_chars(fuel, &strings, string)?;
                return Ok(Value::small_fixnum(string::char_index(&strings, string, TextGroup::cursor_in(&strings, string, operands.get(1))?)? as i64));
            }
            TextGroup::StringIndexToCursor => {
                let string = operands.get(0).as_string(&strings)?;
                TextGroup::spend_chars(fuel, &strings, string)?;
                return TextGroup::cursor_at(&strings, string, string::byte_offset_of(&strings, string, operands.get(1).as_index()?)?);
            }
            TextGroup::StringCursorLt => {
                let ((first, first_text), (second, second_text)) = (TextGroup::cursor_of(operands.get(0))?, TextGroup::cursor_of(operands.get(1))?);
                // Positions in two different texts have no order.
                if first_text != second_text {
                    return Err(Fault::OutOfRange);
                }
                return Ok(Value::boolean(first < second));
            }
            TextGroup::StringCursorOffset => return Ok(Value::small_fixnum(TextGroup::cursor_of(operands.get(0))?.0 as i64)),
            TextGroup::StringOffsetToCursor => {
                let string = operands.get(0).as_string(&strings)?;
                let at = operands.get(1).as_index()?;
                if !string::is_boundary(&strings, string, at) {
                    return Err(Fault::OutOfRange);
                }
                return TextGroup::cursor_at(&strings, string, at);
            }
            TextGroup::StringByteLength => return Ok(Value::small_fixnum(string::byte_len(&strings, operands.get(0).as_string(&strings)?) as i64)),
            TextGroup::StringByteRef => {
                let string = operands.get(0).as_string(&strings)?;
                return Ok(Value::small_fixnum(i64::from(string::byte_at(&strings, string, operands.get(1).as_index()?)?)));
            }
            TextGroup::StringSplit => {
                let string = operands.get(0).as_string(&strings)?;
                let sep = if operands.get(1).is_false() {
                    None
                } else {
                    Some(operands.get(1).as_string(&strings)?)
                };
                TextGroup::spend_chars(fuel, &strings, string)?;
                TextGroup::string_split(mc, string, sep, operands.get(2).is_true(), operands.get(3).is_true())?
            }
            TextGroup::StringTrim => {
                let string = operands.get(0).as_string(&strings)?;
                let sep = if operands.get(1).is_false() {
                    None
                } else {
                    Some(operands.get(1).as_string(&strings)?)
                };
                TextGroup::spend_chars(fuel, &strings, string)?;
                let (left, right, repeat) = (operands.get(2).is_true(), operands.get(3).is_true(), operands.get(4).is_true());
                TextGroup::trimmed(&strings, string, sep, left, right, repeat)?.value()
            }
            TextGroup::StringReplace => {
                let (string, from, to) = (operands.get(0).as_string(&strings)?, operands.get(1).as_string(&strings)?, operands.get(2).as_string(&strings)?);
                TextGroup::spend_chars(fuel, &strings, string)?;
                TextGroup::string_replace(mc, string, from, to, operands.get(3).is_true())?
            }
            _ => return Err(Fault::Malformed),
        };
        Ok(fuel.made(mc, made_of))
    }

    /// Evaluates a symbol or keyword conversion on `operands`.
    #[inline(always)]
    fn run_names<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            TextGroup::SymbolToString => Symbol::of(operands.get(0)).ok_or(Fault::WrongType)?.name(mc).value(),
            TextGroup::StringToSymbol => {
                let strings = Strings::new(mc);
                let name = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
                fuel.made(mc, Symbols::of_arena(mc)?.intern(&strings, name)?.value(mc))
            }
            TextGroup::StringToUninternedSymbol => {
                let strings = Strings::new(mc);
                let name = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
                fuel.made(mc, Symbols::of_arena(mc)?.unique(&strings, name)?.value(mc))
            }
            TextGroup::Gensym => {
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
            TextGroup::IsSymbolInterned => Value::boolean(Symbol::of(operands.get(0)).ok_or(Fault::WrongType)?.is_interned(mc)),
            TextGroup::KeywordToString => Keyword::of(operands.get(0)).ok_or(Fault::WrongType)?.symbol(mc).name(mc).value(),
            TextGroup::StringToKeyword => {
                let strings = Strings::new(mc);
                let name = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
                let symbols = Symbols::of_arena(mc)?;
                let keyword = symbols.keyword(mc, symbols.intern(&strings, name)?)?;
                fuel.made(mc, keyword.value(mc))
            }
            TextGroup::ExternalKind => {
                let name = ExternalRef::of(operands.get(0)).ok_or(Fault::WrongType)?.name(mc);
                fuel.made(mc, Symbols::of_arena(mc)?.intern_str(&Strings::new(mc), name)?.value(mc))
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            TextGroup::IsKeyword => Value::boolean(Keyword::of(operands.get(0)).is_some()),
            TextGroup::IsSymbol => Value::boolean(Symbol::of(operands.get(0)).is_some()),
            TextGroup::IsString => Value::boolean(Strings::new(mc).string(operands.get(0)).is_some()),
            TextGroup::StringInterpolate if operands.count() == 0 => return Err(Fault::Arity),
            TextGroup::StringInterpolate => TextGroup::string_interpolate(mc, operands.get(0), operands.from(1), fuel)?,
            TextGroup::IsChar => Value::boolean(operands.get(0).as_char().is_some()),
            TextGroup::IsStringCursor => Value::boolean(operands.get(0).as_cursor().is_some()),
            TextGroup::CharEq | TextGroup::CharLt | TextGroup::CharGt | TextGroup::CharLe | TextGroup::CharGe if operands.count() == 0 => {
                return Err(Fault::Arity);
            }
            TextGroup::CharEq => Value::boolean(TextGroup::compare_chars(Order::Eq, false, operands.from(0))?),
            TextGroup::CharLt => Value::boolean(TextGroup::compare_chars(Order::Lt, false, operands.from(0))?),
            TextGroup::CharGt => Value::boolean(TextGroup::compare_chars(Order::Gt, false, operands.from(0))?),
            TextGroup::CharLe => Value::boolean(TextGroup::compare_chars(Order::Le, false, operands.from(0))?),
            TextGroup::CharGe => Value::boolean(TextGroup::compare_chars(Order::Ge, false, operands.from(0))?),
            TextGroup::StringLength => {
                let strings = Strings::new(mc);
                Value::small_fixnum(string::len(&strings, strings.string(operands.get(0)).ok_or(Fault::WrongType)?) as i64)
            }
            TextGroup::StringAppend => TextGroup::string_append(mc, operands.from(0), fuel)?,
            TextGroup::Substring | TextGroup::StringToList if !(1..=3).contains(&operands.count()) || self == TextGroup::Substring && operands.count() == 1 => {
                return Err(Fault::Arity);
            }
            TextGroup::Substring | TextGroup::StringToList => {
                let strings = Strings::new(mc);
                let string = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
                let cursors = operands.count() > 1 && operands.get(1).as_cursor().is_some() || operands.count() > 2 && operands.get(2).as_cursor().is_some();
                let part = if cursors {
                    // With a cursor at either end, both ends are taken as byte offsets. No characters are counted for a cursor.
                    let start = TextGroup::offset(&strings, string, operands.get(1))?;
                    let end = if operands.count() > 2 {
                        TextGroup::offset(&strings, string, operands.get(2))?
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
                if self == TextGroup::Substring {
                    fuel.made(mc, part.value())
                } else {
                    // The characters are gathered in a scratch vector first.
                    let count = string::len(&strings, part);
                    Fault::check_room(mc, ragwort_types::pair::Pairs::room(count).saturating_add(ragwort_types::vector::Vectors::room(count)))?;
                    fuel.spend_work(mc, count as u64)?;
                    let mut chars = ScratchVec::new(mc);
                    for character in string::chars(&strings, part) {
                        chars.push(Value::char(character))?;
                    }
                    fuel.made(mc, Pairs::new(mc).list(&chars)?)
                }
            }
            TextGroup::StringEq | TextGroup::StringLt | TextGroup::StringGt | TextGroup::StringLe | TextGroup::StringGe if operands.count() == 0 => {
                return Err(Fault::Arity);
            }
            TextGroup::StringEq => Value::boolean(TextGroup::compare_strings(mc, Order::Eq, false, operands.from(0), fuel)?),
            TextGroup::StringLt => Value::boolean(TextGroup::compare_strings(mc, Order::Lt, false, operands.from(0), fuel)?),
            TextGroup::StringGt => Value::boolean(TextGroup::compare_strings(mc, Order::Gt, false, operands.from(0), fuel)?),
            TextGroup::StringLe => Value::boolean(TextGroup::compare_strings(mc, Order::Le, false, operands.from(0), fuel)?),
            TextGroup::StringGe => Value::boolean(TextGroup::compare_strings(mc, Order::Ge, false, operands.from(0), fuel)?),
            TextGroup::StringJoin if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            TextGroup::StringJoin => {
                let separator = if operands.count() == 2 {
                    Some(operands.get(1))
                } else {
                    None
                };
                TextGroup::string_join(mc, operands.get(0), separator, fuel)?
            }
            TextGroup::CharToInteger => Value::small_fixnum(i64::from(u32::from(operands.get(0).as_char().ok_or(Fault::WrongType)?))),
            TextGroup::IntegerToChar => {
                let code = operands.get(0).as_fixnum().ok_or_else(|| operands.get(0).not_fixnum(mc))?;
                Value::char(u32::try_from(code).ok().and_then(char::from_u32).ok_or(Fault::OutOfRange)?)
            }
            _ => return Err(Fault::Malformed),
        })
    }
}
