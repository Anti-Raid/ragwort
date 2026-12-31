//! Whether code that runs during expansion can keep what it gets.

use std::collections::HashSet;

use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_core::Traits;
use ragwort_common_core::objects;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::kind::Basic;

use super::{Core, Place, Prim, Request};

/// The most variables of its module that a procedure can read and still count as one that keeps nothing. It bounds what a module holds for each of its definitions.
const MAX_SLOTS: usize = 16;

/// What a procedure that keeps nothing itself reads other procedures from. It only keeps nothing if they do not either.
#[derive(Debug, Default)]
pub struct Callees<'gc> {
    /// The boxes of compile-time variables.
    pub boxes: Vec<Value<'gc>>,
    /// The variables of the module, each once.
    pub slots: Vec<u32>,
}

impl<'gc> Core<'gc> {
    /// Returns whether a call of this procedure keeps nothing: once it has returned, only its result can hold a value that it was given, if the procedures among its arguments keep nothing.
    /// `None` if it might keep something. The core form must be a `lambda`, or a variable or an import that holds the procedure.
    /// A `let` or `letrec` can be around the `lambda`, if it only binds constants and other `lambda`s: what it binds stays from one call to the next.
    ///
    /// The code can only get at new values, its arguments, constants, imports that keep nothing, and what it reads its [`Callees`] from. A constant cannot change, so there is nothing to put
    /// a value into that outlasts the call, and a `set!` of a variable that the call itself binds is fine. Everything else that could keep a value is refused: other imports, coroutines, continuations and
    /// functions of the host.
    pub fn keeps_nothing(&self, mc: &Mutation<'gc>) -> Option<Callees<'gc>> {
        let (mut core, mut lasting) = (self.bare(), HashSet::new());
        let mut todo = Vec::new();
        while let Core::Let(binds, body) | Core::Letrec(binds, body) = core {
            for (var, init) in binds {
                if !matches!(init.bare(), Core::Lambda(_) | Core::CaseLambda(_) | Core::OptionalLambda(_) | Core::Quote(_)) {
                    return None;
                }
                lasting.insert(*var);
                todo.push(init);
            }
            core = body.bare();
        }
        if !matches!(core, Core::Lambda(_) | Core::CaseLambda(_) | Core::OptionalLambda(_) | Core::Ref(Place::Slot { .. }) | Core::Import(_)) {
            return None;
        }
        todo.push(core);
        let mut callees = Callees::default();
        while let Some(core) = todo.pop() {
            match core {
                Core::Intrinsic(Prim::Intrinsic(Intrinsic::Unbox), args, _) => {
                    if let [Core::Quote(value)] = args.as_slice() {
                        callees.boxes.push(*value);
                        continue;
                    }
                }
                Core::Intrinsic(prim, ..) | Core::ApplyIntrinsic(prim, ..) if !prim.keeps_nothing() => return None,
                Core::Quote(value) if !Self::is_inert(mc, *value) => return None,
                Core::Import(import) if !import.export.keeps_nothing => return None,
                Core::Ref(Place::Slot { slot, .. }) if !callees.slots.contains(slot) => {
                    if callees.slots.len() == MAX_SLOTS {
                        return None;
                    }
                    callees.slots.push(*slot);
                }
                Core::Set(Place::Slot { .. }, _) => return None,
                Core::Set(Place::Local(var), _) if lasting.contains(var) => return None,
                _ => {}
            }
            core.parts(&mut todo);
        }
        Some(callees)
    }

    /// Returns whether the constant `value` is data that cannot change, and not a procedure, which could keep what it is called with.
    fn is_inert(mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
        match Basic::of(value) {
            Basic::Other => value.downcast::<objects::SyntaxPattern>(mc).is_some() || value.downcast::<objects::SyntaxTemplate>(mc).is_some(),
            Basic::Table | Basic::TableType | Basic::External => false,
            _ => true,
        }
    }
}

impl Prim {
    /// Returns whether the operation puts none of its arguments anywhere but into its result.
    fn keeps_nothing(self) -> bool {
        match self {
            Prim::Intrinsic(intrinsic) => {
                let traits = intrinsic.traits();
                // These only make a new value, or look at their arguments. The traits do not say so, since a call can fail or allocate much.
                let makes_a_value = matches!(
                    intrinsic,
                    Intrinsic::SyntaxE
                        | Intrinsic::SyntaxToDatum
                        | Intrinsic::DatumToSyntax
                        | Intrinsic::BoundIdentifierEq
                        | Intrinsic::FreeIdentifierEq
                        | Intrinsic::SyntaxProperty
                        | Intrinsic::SyntaxWithProperty
                        | Intrinsic::GenerateTemporaries
                        | Intrinsic::MakeSyntaxError
                        | Intrinsic::SyntaxMatch
                        | Intrinsic::SyntaxBuild
                        | Intrinsic::MakeError
                        | Intrinsic::Append
                        | Intrinsic::Reverse
                        | Intrinsic::VectorToList
                        | Intrinsic::ListToVector
                        | Intrinsic::SymbolToString
                        | Intrinsic::StringToSymbol
                        | Intrinsic::StringToUninternedSymbol
                        | Intrinsic::Gensym
                        | Intrinsic::KeywordToString
                        | Intrinsic::StringToKeyword
                        | Intrinsic::NumberToString
                        | Intrinsic::StringAppend
                        | Intrinsic::StringJoin
                        | Intrinsic::Substring
                        | Intrinsic::StringToList
                        | Intrinsic::ListToString
                        | Intrinsic::StringUpcase
                        | Intrinsic::StringDowncase
                        | Intrinsic::StringFoldcase
                        | Intrinsic::StringToVector
                        | Intrinsic::VectorToString
                        | Intrinsic::MakeString
                        | Intrinsic::StringSplit
                        | Intrinsic::StringTrim
                        | Intrinsic::StringReplace
                        | Intrinsic::StringFindCursor
                        | Intrinsic::StringFindLastCursor
                        | Intrinsic::StringCursorStart
                        | Intrinsic::StringCursorEnd
                        | Intrinsic::StringCursorNext
                        | Intrinsic::StringCursorPrev
                        | Intrinsic::StringCursorToIndex
                        | Intrinsic::StringIndexToCursor
                        | Intrinsic::StringCursorEq
                        | Intrinsic::StringCursorLt
                        | Intrinsic::StringCursorOffset
                        | Intrinsic::StringOffsetToCursor
                        | Intrinsic::FailWrongType
                        | Intrinsic::FailOutOfRange
                        | Intrinsic::ErrorObjectMessage
                        | Intrinsic::ErrorObjectKind
                );
                // What these change holds only text, which has no syntax in it and calls nothing.
                let of_text = matches!(
                    intrinsic,
                    Intrinsic::MakeStringBuilder
                        | Intrinsic::StringBuilderAdd
                        | Intrinsic::StringBuilderToString
                        | Intrinsic::MakeStringBuffer
                        | Intrinsic::StringBufferAdd
                        | Intrinsic::StringBufferLength
                        | Intrinsic::StringBufferToString
                );
                makes_a_value || of_text || traits.contains(Traits::FOLD) || traits.contains(Traits::DISCARD)
            }
            // The procedure that is called is one that the code could call itself.
            Prim::Request(Request::Raise | Request::Apply | Request::Receive | Request::Collect) | Prim::Values => true,
            _ => false,
        }
    }
}
